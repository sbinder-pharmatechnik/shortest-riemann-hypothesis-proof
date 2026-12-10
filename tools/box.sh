#!/bin/bash
# box.sh [--net] CMD...   (10.12.2026)
# Runs CMD in a bubblewrap sandbox for the RH-golf work. Inside, of the whole home directory only
# ~/Boxen/rh-golf exists (read-write); /usr and a few /etc files are read-only; no network unless
# --net is given. The Lean build runs code from the proof repositories while elaborating, so it is
# always started through this script, without --net.
set -euo pipefail
BOX=/path/to/rh-golf
TC=$BOX/tc/lean-4.35.0-linux
NET=0
if [ "${1:-}" = --net ]; then NET=1; shift; fi
[ $# -gt 0 ] || { echo "usage: box.sh [--net] CMD..." >&2; exit 2; }
case "$PWD/" in "$BOX"/*) DIR=$PWD ;; *) DIR=$BOX ;; esac

ETC=$BOX/tools/etc
mkdir -p "$ETC" "$BOX/home"
printf 'root:x:0:0:root:/root:/sbin/nologin\nuser:x:%s:%s:user:%s:/bin/bash\n' "$(id -u)" "$(id -g)" "$BOX/home" > "$ETC/passwd"
printf 'root:x:0:\nusers:x:%s:\n' "$(id -g)" > "$ETC/group"
printf '127.0.0.1 localhost box\n' > "$ETC/hosts"

BW=(bwrap --unshare-all --die-with-parent --new-session --hostname box
  --ro-bind /usr /usr
  --symlink usr/bin /bin --symlink usr/sbin /sbin --symlink usr/lib /lib --symlink usr/lib64 /lib64
  --ro-bind /etc/alternatives /etc/alternatives
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache
  --ro-bind /etc/pki /etc/pki
  --ro-bind-try /etc/crypto-policies /etc/crypto-policies
  --ro-bind-try /etc/ssl /etc/ssl
  --ro-bind /etc/protocols /etc/protocols
  --ro-bind /etc/services /etc/services
  --ro-bind "$ETC/passwd" /etc/passwd
  --ro-bind "$ETC/group" /etc/group
  --ro-bind "$ETC/hosts" /etc/hosts
  --proc /proc --dev /dev
  --tmpfs /tmp --dir /var --tmpfs /var/tmp
  --tmpfs /home
  --bind "$BOX" "$BOX"
  --chdir "$DIR"
)
if [ "$NET" = 1 ]; then
  BW+=(--share-net --ro-bind /etc/resolv.conf /etc/resolv.conf)
fi
BW+=(--remount-ro /)
# LEAN_*, LAKE_*, RHGOLF_* and MATHLIB_* variables of the caller are passed through
while IFS='=' read -r k v; do
  case "$k" in LEAN_NUM_THREADS) ;; LIBRARY_PATH|LEAN_*|LAKE_*|RHGOLF_*|MATHLIB_*) BW+=(--setenv "$k" "$v") ;; esac
done < <(env)
exec env -i "${BW[@]}" \
  --setenv HOME "$BOX/home" --setenv USER user --setenv LOGNAME user --setenv SHELL /bin/bash \
  --setenv PATH "$TC/bin:/usr/local/bin:/usr/bin" --setenv LANG C.UTF-8 --setenv TERM dumb \
  --setenv LEAN_NUM_THREADS "${LEAN_NUM_THREADS:-28}" \
  --setenv SSL_CERT_FILE /etc/pki/tls/certs/ca-bundle.crt \
  --setenv CURL_CA_BUNDLE /etc/pki/tls/certs/ca-bundle.crt \
  -- "$@"
