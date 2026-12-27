# Live double-slit test

The target is one upstream launch and two outgoing signals under the exact
C19 V3.7 update. The two openings are properties of the initial material.
No launch is placed at an opening. No site is held or masked in the update.
The both-open, left-open, right-open, solid-wall, and free controls use the
same incident preparation. A positive result requires aperture-local
transmission, suppression by the solid wall, and propagation away from both
openings. Comparing only the earliest nonzero samples is insufficient.
Connection to the existing screen theorem would require a quantitative
outgoing-wave match on the same encounter. Readouts here use lattice
coordinates and the sitewise transverse field.

- YoungInterference at `2c317021fdc68409bb4e099621270bee611c219a`.
  Apply `Native.history_lift` and `Native.variational_history` to the
  arbitrary material preparations in the zero-Ψ real slice. The previous
  `OutgoingScreen.screen_family` supplies its own two prepared pulses.
- C19Core at `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
  The same `InfiniteDynamics.next`, `free`, and positive C19 weights
  supply the update, full-history anchor, and sign of the spring at
  extrema. Both fields are updated even when one field vanishes by symmetry.
- LeanTunnelingDerivation at `f4425ea289a7f7da5fcffb7d2e9f9586c9a7c826`.
  `Tunneling.no_compact_regulator_plateau` and
  `Tunneling.sharp_lead_obstruction` concern one-dimensional harmonic
  leads. Those assumptions do not cover a 3D static positive real χ wall
  or a transient Ψ-occupied optical wall. Reuse the idea of testing
  stationarity directly and derive the relevant exact obstruction here.

C19Workspace discovery was attempted in the shared workspace and in the
registered Young worktree. Unregistered neighboring projects and a missing
public snapshot blocked the automatic searches. The owner and dependency
revisions above were inspected directly. A public LeanPool PR search returned
no double-slit proposal. These are discovery coverage limits.

## What Lean tests

One transverse pulse is present on the upstream plane (depth zero) on the
second launch layer. The adjacent wall plane contains axial Ψ and χ. The
left and right openings are centered at transverse coordinates −12 and
+12. They are eleven lattice sites wide and run along the unused axis.
The finite witness uses step 1/16. On the solid part of the wall the two Ψ
launch samples are 11 and 22, and χ starts at 15. These are initial data
for a transient wall. There is no forcing after launch. Outside
the wall the initial axial χ is 19 and Ψ is zero.

- [Native bridge](LeanYoungInterferenceDerivation/SlitPlanar.lean) derives
  the coupled planar update from the unchanged complex C19 action.
  The rational certificate follows that update and uses Lean kernel
  reduction to check strict inequalities. The planar references are used
  only inside matching finite causal cones of the same 3D history.
- [Live controls](LeanYoungInterferenceDerivation/LiveSlits.lean) certify
  both apertures at once. At layer 4 and depth 2, the open transverse
  reading exceeds 0.012 and the filled reading lies between 0 and 0.006.
  At layer 5 and depth 3, the open reading exceeds 0.00078 and the filled
  reading lies between 0 and 0.00049. The reading halfway between the
  openings agrees with the filled control in this interval. Removing the
  one incident component from the initial data gives a strictly zero
  transverse reading everywhere and at every layer on the axial slice.
- [Wall obstruction](LeanYoungInterferenceDerivation/SlitBarrier.lean)
  proves that a positive real static χ wall with a common direction and
  Ψ identically zero cannot exist on a finite periodic lattice. At a
  minimum below 19 and at a maximum above 19, the spring and restoring
  well contribute with the same sign. The first transverse response two
  hops ahead is also independent of the radial profile on this slice.
  A first nonzero arrival alone therefore cannot establish an aperture.

## Independent numerical check

[The reproducible test](experiments/live_slit_controls.py) uses a
longitudinally localized incident packet and a rotating Ψ wall with χ
initialized from the homogeneous local balance. The wall and both fields
evolve freely. The numerical preparation differs from the short real-valued
Lean witness. Five histories share the same incident pulse and compare
both open, each individually open, solid wall, and no barrier. The projected
stencil and update were checked against direct enumeration of the full 3D
stencil and complex field forces. The table reports the ratio of
time-integrated transverse amplitude squared with both openings present to
the reading behind the same opening when it is filled.

| Sites behind the wall | Step 0.025 | Step 0.0125 |
| ---: | ---: | ---: |
| 3 | 15.89 | 15.68 |
| 7 | 11.70 | 11.54 |
| 11 | 8.72 | 8.62 |

The exact result establishes two local transmitted outputs at successive
depths. The longer numerical run tracks both outputs farther downstream.
The filled wall leaks in both tests. No theorem yet matches the emitted
histories to the long-range pulse family in the earlier Young screen proof.
An unsupported permanent material wall, spatial refinement at fixed physical
geometry, and an internally calibrated detector remain open.
