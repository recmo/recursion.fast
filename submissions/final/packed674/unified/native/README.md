# Unified WHIR native checks

Run these commands from the repository root in the Nix development shell.
Set `PACKED674_STAGE` to an unpacked packed674 native release with
`src/crates` and the generated Q matrices available in the stream’s setup.
The default stage is `.lake/674work/native-agent/release`.
The tests stage examples under the build directory. They leave the runner
and the submitted assembly unchanged.

```bash
u=submissions/final/packed674/unified
out="$PWD/.lake/674work/unified"
mkdir -p "$out"
ps -eo pid,etime,rss,comm --sort=-rss | head
nice -n 19 bash "$u/native/test.sh"
UNIFIED_FIXTURE="$out/opening-fixture.bin" nice -n 19 bash "$u/native/test.sh" --ignored
nice -n 19 bash "$u/native/check-typed.sh" "$out/stream15" "$out/fixture16.bin" "$out/typed-test"
nice -n 19 bash "$u/witness/check-tree.sh" "$out/stream15" "$out/fixture16.bin" "$out/integrated-test" joint
```

The stream directory supplies `vk.hex`, `statements`, `proof-15.bin` and
`setup/lvm6-q{,-leaf}.bin`. The fresh leaf is exactly 4 MiB.
Use the release Lean environment containing `RecursionFast.Badge` and the
staged submission modules. Prepend the directory containing the built
`UnifiedFast.olean` and `UnifiedEmit.olean` modules to `LEAN_PATH`.
Use absolute paths to the sources and fixtures when running from the
staged Lean project.

```bash
lean -j1 -s524288 --run "$u/native/CheckOpening.lean" "$out/opening-fixture.bin"
lean -j1 -s524288 --run "$u/native/CheckTyped.lean" "$out/typed-test"
lean -j1 -s524288 --run "$u/native/CheckJoint.lean" "$out/integrated-test"
```

- The opening fixture commits a 22-bit stack and exercises both opening
  levels. It uses synthetic phase claims. The full arithmetic verifier
  must reject it.
- The typed test uses the two authenticated checkpoint children, the
  fresh leaf, and both actual Q matrices. It checks all four resulting
  claims against the first half of the stack and separately replays the
  typed reduction in Lean.
- The joint fixture uses one transcript throughout. The tree and node
  reductions submit their claims to the same opener. Lean reassembles
  the argument from the trace, checks both statement requests and rejects
  changes to the key, statement pair, parameters, commitment and trace.
  The fixture uses a local test oracle. It does not test signing,
  the full submission dispatch, knowledge soundness or secure replay.
