# Screen and finite-amplitude extension

The release gate is a single theorem connecting prepared waves under exact
V3.7 to a local observation of two-source fringes. Phase must follow from
travel, the reference cannot be assumed to give the target pattern, and the
claim must state the order of launch-strength, lattice refinement and
far-screen limits. A finite aperture reads a bounded group of sites, not
a spatial Fourier projection over the whole periodic grid. No live aperture
material is assumed to emerge in this preparation.

- Young owner df9c8ffe6b24cbd6866f1e2f56e65823b3d41f95,
  Native.history_lift and Native.launched_derivative anchor the exact
  history and its first variation. The new implication is quantitative
  finite-amplitude agreement and locality of the detector.
- Core c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7,
  LongWaveConvergence.longWave_convergence uses a collinear force and
  native-time scaling. That statement does not give a fixed physical
  optical flight; review the centered work bound for a separate spring
  convergence result on the transverse slice.
- Lorentz 6c175dafcedbaa08ef65dc3f644a30d117abd60a,
  propagating_packet_bound and aperture_error apply to specified chart
  packets and matched windows. They guide the detector bound. Any actual
  reuse needs a compiled matching application. A fixed finite packet
  certificate alone cannot identify an outgoing screen limit.
- Lensing RefinedFlight is a counterexample to treating unchanged cell-scale
  phase data as samples of one smooth physical waveform. Scale the source,
  wavelength and receiver in the same fixed physical coordinates first,
  and keep wraparound outside the detector window.

Stages

1. Exact rescaling of the radial well and transverse remainder at nonzero
   launch strength, with an amplitude-uniform detector estimate over a
   fixed finite history.
2. A detector with finite spatial and temporal support, stability under
   sampling and refinement, and a derivation of its observable from the
   same two native launch layers.
3. A finite-distance path-length error estimate and a far-distance fringe
   theorem for both launch signs. Show nonzero single-source detection
   and handle the conversion between measurement units independently of
   the fringe fit.
4. Verify, axiom-audit and red-team the joined conclusion; count only
   qualifying project Lean lines. Prepare an official LeanPool port only
   when the end-to-end gate passes.

Discovery checked the current owner source, the pinned Core source and the
available public snapshot. The fresh owner-target preflight can be blocked by
other unregistered local worktrees; a missing snapshot is a coverage gap,
not evidence of novelty.

The implementation imports Core's synchronous centered state update and
`LongWaveEquations.spring_consistency`. It retains the norm-19 homogeneous
reference, the flat sixth-power density well, the directed C19 exterior-area
bonds, and the direct vector χ spring. On the invariant Ψ-zero preparation
the area term vanishes and the spring still propagates the transverse launch.
The two governing field equations therefore remain the ones from Core.

Framework source SHA-256
`57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33`.
Machine-readable lock SHA-256
`aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76`.
