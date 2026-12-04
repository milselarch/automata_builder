#!/bin/sh
# Set up a Lean/Lake build for this repository on a musl/Alpine sandbox (no elan:
# elan refuses musl).  The prebuilt Lean toolchain at /workspace/.lean is glibc, so
# everything runs inside a Debian chroot.
#
#   sh scripts/setup_lean_alpine.sh
#   lake-here build            # from lean/
#
# This is the machine-agnostic recipe.  If the sandbox provides a cache at
# /workspace/lean-env (rootfs tarball + helpers), that one is faster; see its
# README.  Known-good state of the VM this was developed on is described in
# findings/lean_env_rebuild.md.
set -e
ROOT=${ROOT:-/ub}
TOOLCHAIN=${TOOLCHAIN:-/workspace/.lean/lean-4.35.0-linux}
CACHE=${CACHE:-/workspace/lean-env/cache}

# 1. host bits: the toolchain is glibc-linked, so Lean needs the ABI shims
apk add --no-cache gcompat libstdc++ >/dev/null

# 2. glibc userland
if [ ! -x "$ROOT/bin/bash" ]; then
  if [ -f "$CACHE/debian-bookworm-lean-rootfs.tar.gz" ]; then
    mkdir -p "$ROOT"
    tar -xzf "$CACHE/debian-bookworm-lean-rootfs.tar.gz" -C "$ROOT"
  elif [ -f /workspace/lean-env/pull_rootfs.py ]; then
    python3 /workspace/lean-env/pull_rootfs.py
  else
    echo "no rootfs cache and no puller; install one of:" >&2
    echo "  /workspace/lean-env/pull_rootfs.py (or a debian rootfs tarball in $ROOT)" >&2
    exit 1
  fi
fi

# 3. mounts: /proc and /dev are required (Lean runs `lean --print-prefix`), the
#    repository is bind-mounted so the chroot sees a normal checkout
mkdir -p "$ROOT/proc" "$ROOT/dev" "$ROOT/workspace" "$ROOT/run/gondolin"
mountpoint -q "$ROOT/proc"      || mount --bind /proc "$ROOT/proc"
mountpoint -q "$ROOT/dev"       || mount --bind /dev "$ROOT/dev"
mountpoint -q "$ROOT/workspace" || mount --bind /workspace "$ROOT/workspace"

# 4. the sandbox MITMs TLS; without this CA git/curl/`lake exe cache get` hang
if [ -f /run/gondolin/ca-certificates.crt ]; then
  cp /run/gondolin/ca-certificates.crt "$ROOT/run/gondolin/ca-certificates.crt"
fi

# 5. chroot-side toolchain access + git ownership (packages are owned by uid 1000)
cat > "$ROOT/usr/local/bin/lake-in" <<'IN'
#!/bin/sh
export HOME=/root
export PATH=/workspace/.lean/lean-4.35.0-linux/bin:/usr/local/bin:/usr/bin:/bin
export CURL_CA_BUNDLE=/run/gondolin/ca-certificates.crt
export SSL_CERT_FILE=/run/gondolin/ca-certificates.crt
cd /workspace/automata_builder/lean || exit 1
exec lake "$@"
IN
chmod +x "$ROOT/usr/local/bin/lake-in"
printf '#!/bin/sh\nexec chroot %s /usr/local/bin/lake-in "$@"\n' "$ROOT" > /usr/local/bin/lake-here
chmod +x /usr/local/bin/lake-here
chroot "$ROOT" /bin/bash -c 'export HOME=/root; git config --global --add safe.directory "*"' >/dev/null

# 6. dependencies (only if the checkout is missing)
if [ ! -d lean/.lake/packages/aeneas ]; then
  lake-here update       # clones aeneas + mathlib + the rest at the manifest revs
  lake-here exe cache get  # mathlib oleans from https://cache.mathlib.org (~4 GB)
fi

lake-here --version
echo "ready; build with: lake-here build"
