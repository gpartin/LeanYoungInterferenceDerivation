# Far-field handoff from the live slit encounter

The release gate is the far-screen fringe pattern from the actual exact
V3.7 history of the two apertures. This requires a local downstream
detector, a range or refinement limit, and a nonzero single-aperture
reference. No outgoing profiles, frozen material, fitted phases or
free-propagation restarts may satisfy this gate.

Sources inspected before the proof:

- `120beb0aedbf55bd739d0be0a7afdea29f5035a3` in this repo supplies
  `LiveSlits.encounter`, the exact data for the transient, and
  `two_local_outputs`, the short single-launch control.
- That revision also supplies `Causality.causal_box` and
  `reinforcement_factor`. The former controls the aperture interaction
  before their causal cones meet. The latter converts a *derived* shift of
  the measured field to the Young factor.
- `OutgoingScreen.screen_family` at
  `2c317021fdc68409bb4e099621270bee611c219a` requires prepared compact
  spherical launches on a homogeneous transverse reference. The live
  openings are infinite strips, the wall has nonzero Ψ and the earlier
  theorem does not identify the two outgoing histories.
- C19Core stays at `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
  The C19Workspace shared-cache preflight passed. The discovery command
  hit unregistered neighboring checkouts. Direct source inspection and
  the public PR search cover the sources named above.

The finite-window repair is to prove, from native causality and translation,
that the actual solid-wall-subtracted output is exactly a pair of translates
before the cones overlap. The finite angular Fourier readout is then
computable from that same history. A separate large-range propagation test
must determine whether it transfers to a local screen.

## Lean result

`SlitDirectional.causal_aperture_split` applies throughout the first six
layers. Before the two causal cones overlap, the simultaneous-open excess
equals the sum of the single-open excesses. Translation equivariance of the
full two-field update gives an exact 24-cube shift between the single-open
controls for every layer. With the finite Fourier receiver covering their
causal support, `angular_window_young` gives the exact intensity multiplier
`4 cos²(12k)`, with the same temporal weights for both openings. The
earlier `opening_advantage` supplies a nonzero spatial signal on that row.

`SlitScreenTransfer.local_screen_error` bounds the intensity discrepancy at
one downstream site in terms of two directly defined complex amplitude errors.
One compares the simultaneous-open measurement with the sum of the two
single-open measurements. The other compares the relative propagation phase
with the angular law. A distant-screen theorem still requires decay of these
errors relative to a nonzero reference, through causal overlap and propagation.

## Cause and attempted repairs

The original step of 1/16 drove the wall past a field magnitude of one million
by layer 9 both with and without illumination. The no-wall control stayed
bounded over the test. Lean verifies that at radial χ = 24 the native radial
well alone exceeds the local scalar centered-step threshold at step 1/16.
The coupled wall also has material and neighbor terms, so that calculation
identifies a stiffness risk. The independent no-incident run and step
refinement isolate the observed failure to the wall-and-update combination.

The smaller step of 1/256, keeping the current wall profile and its initial
finite-difference rates, stayed bounded over the tested interval. At depths 30
and 60, the first nominal dark fringe improved from 0.474 to 0.284 in
normalized intensity. The finite-position Young target was 0.007 at depth 60.
Reducing the incident amplitude by a factor of ten gave 0.825 at the same
depth. Relative non-additivity rose to 25% in that weaker run. Correcting the
angular target for C19 lattice dispersion changed its depth-60 RMS shape
discrepancy from 0.677 to 0.678. The weak launch and lattice phase correction
therefore leave the propagation gap open in this test.

An alternate wall preparation starts the material Ψ in rotation with χ set to
its bulk balance. It retains two live fields, the slit geometry and the V3.7
update. With one narrow-band incoming pulse it gave the following diagnostic
at step 0.025. A bright center has ideal normalized intensity 2.

| Screen depth in cubes | Center | First nominal dark fringe | RMS shape discrepancy | Relative non-additivity |
| ---: | ---: | ---: | ---: | ---: |
| 45 | 2.014 | 0.219 | 0.392 | 0.84% |
| 65 | 2.016 | 0.118 | 0.260 | 0.71% |
| 80 | 2.017 | 0.082 | 0.135 | 0.66% |

These tests use coordinate detectors and translation invariance along
the slit length. They exercise the periodic, three-dimensional C19 stencil
in that invariant geometry. They give finite-distance diagnostics for a
distinct preparation. Fixed-physical-scale refinement and a local propagation
bound for the original barrier remain open.

Run the diagnostics with the following commands from the repository root.

```text
python experiments/live_slit_far_field.py original --step 0.0625 --duration 2
python experiments/live_slit_far_field.py timestep --step 0.00390625
python experiments/live_slit_far_field.py timestep --step 0.00390625 --amplitude 0.1
python experiments/live_slit_far_field.py balanced --step 0.025
```

## Restart plan for the exact original screen

The requested finish line is a long-range local detector fringe law with a
nonvanishing single-opening reference from the same fixed-step history. The
only live input is the existing incoming layer plus the existing material
layers. No restarted outgoing states, frozen wall, prescribed propagation
phase or altered action can close that gate.

At owner revision `5c080f18ee81e0f1860d0a6e2dc9517fd0cc99a4`,
`SlitPlanar.native_history` identifies the full update on a planar
solid patch, `Causality.causal_box` transfers a sufficiently wide patch
from the actual two-slit shot, and `SlitScreenTransfer.local_screen_error`
gives the precise screen defects. Core remains pinned at
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The prepared-sphere
`OutgoingScreen.screen_family` cannot be used on this wall. The
C19Workspace discovery invocation reported missing registry entries,
including this owner. The registered Young workspace and directly inspected
proof sources supply the named dependencies.

The first check is an exact enclosure of the loaded wall, with and without
the incident signal, at the original step. Then test the time-gating repair
under the actual causal speed of the update. A failed stability premise
obstructs the existing stable-propagation argument. A proof that all possible
local detector limits fail would require a separate screen-level obstruction.

The registered Young workspace also reported missing entries for three
neighboring checkouts. Its public search requires a public C19Core snapshot
that is absent locally. The exact pinned local C19Core was available and
used by the shared-cache build.

## Same-history moving window

The wall certificate evaluates rounded rational enclosures of the exact
nonlinear recurrence. At layer 12 and native step 1/16, the axial χ of a
solid patch exceeds `10^32` with and without the original light. Native
finite propagation transfers the lit result to baseline 30, depth 1 on
the actual two-slit history. The no-light calculation preserves the wall
preparation and omits the incident transverse input.

A detector beyond depth 13 sees zero aperture contrast throughout the
window ending at layer 12. A moving window makes a different repair.
`leading_region_exact` proves that retaining only sites ahead of a boundary
that advances one depth per layer computes the original values of both
fields in that region. This lets a detector follow the leading signal on
the same history. `leading_window_misses_long_wave` proves a limitation
of any fixed delay. At sufficient depth it has already passed the arrival
scheduled by the continuum speed √12.

A coordinate-screen run used delay 7 at the original step, wall and launch.
The peaks below are absolute transverse contrasts after subtracting the
solid-wall reading. The midpoint rises relative to the two broadened
lobes while the entire precursor becomes extremely faint.

| Screen depth in cubes | Peak contrast | Midpoint amplitude / peak |
| ---: | ---: | ---: |
| 20 | 5.96e-21 | 0.0095 |
| 40 | 4.18e-46 | 0.0816 |
| 70 | 7.64e-85 | 0.234 |
| 100 | 5.33e-124 | 0.386 |

The finite samples show near-additivity and no repeating troughs in that
window. The absolute peak and profile are numerical diagnostics. The
remaining implication is a local screen bound around the slower optical
arrival with a nonzero reference and controlled phase and additivity
defects. The exact wall escape and the leading-window timing restriction
leave that implication open.

```text
python -B experiments/live_slit_far_field.py leading --delay 7
```

## Late-arrival isolation plan

At owner revision `1420ea4`, `SlitScreenGate.leading_region_exact`
preserves the leading history and `leading_window_misses_long_wave`
excludes the fixed-delay repair at the long-wave schedule. The lit solid
patch certificate establishes loss of stability in χ. It leaves open
whether the transverse aperture signal alone can be recovered after
subtracting the identical sealed run.

The staged check is to derive the two-coordinate update directly from
the same 18 native bonds, enclose the actual lit edge and sealed control
beyond the wall, then test frequency demodulation and short smoothing
windows on that matched transverse reading. For the requested pass the
original launch and wall must give a nonzero slower precursor or
propagating tone at a local detector, with Young phase and additivity
errors controlled as detector range increases. Artificial outgoing
profiles, a moved wall, a changed launch, and an altered update cannot
enter the live side. A local broadband impulse proves a scoped filter
obstruction. A far-screen no-go would need estimates at unbounded depth.

The pinned C19Core is `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
The proof providers are the existing exact-history, causal-box and
rounded wall-enclosure modules. The prepared-sphere receiver theorem
still lacks a matched live-source handoff.

### Native source split and filter test

The sheet reduction retains both live fields and follows the original
three-dimensional action on the preparation invariant along the slit length.
The projected stencil sums the same 18 native bonds into four cardinal
weights of 4 and four diagonal weights of 1. The matched transverse history
starts with zero contrast. Lean proves that it is the retarded response
of the native spring operator driven by the difference of the two actual
nonlinear transverse loads. Removing the entire drive gives the zero
response.

The early cutoff keeps drive indices 0 through 4. Those updates produce
layers through 6, the interval with independent aperture contributions
already proved by finite propagation. The full observed history equals
the sum of the retarded early and late responses at every site and layer.
The early term contains two exact translates separated by 24 cubes and
has the Young angular cosine-squared factor at any downstream depth.
The cutoff acts on the observed drive. It introduces no outgoing Cauchy
profiles into the live history.

The coordinate screen of the isolated early term selects the C19
frequency at an axial wavelength of 9 cubes. The normalized bright
center was 2 at all four distances. The carrier, receive window and
spatial stencil were identical across aperture controls. Doubling the
periodic box reproduced the following values to the reported precision.

| Depth in cubes | First nominal dark intensity | RMS fringe-shape error |
| ---: | ---: | ---: |
| 25 | 0.392 | 0.435 |
| 45 | 0.173 | 0.292 |
| 70 | 0.0945 | 0.204 |
| 100 | 0.0604 | 0.134 |

The numerical full record still contains the late drive. After subtracting
the lit sealed control, the magnitude at baseline −18 and depth 2 at
layer 10 was about 3.46e48. At that update the largest local transverse
force contribution in the open run was the reciprocal area term
(about −8.85e50, compared with −2.13e40 from the direct spring).
Arbitrary-exponent runs at 30 and 60 digits reproduced the same reported
magnitudes. At depth 4, layer 19 and depth 6, layer 29, the base-ten
logarithms of absolute contrast were about 4.95e9 and 5.13e18, respectively.
The depth and layer choices are near the candidate slower arrival
schedule. The results are finite numerical diagnostics.

The local three-tap inequality explains why changing the selected
frequency or using the alternating-mode smoother can fail. If the
last sample dominates the earlier two by the stated bounds, the
resulting tone or smoothed reading still has a large contribution
from that last sample.

Lean also proves that a local time-window measurement is the sum of
the early-source and late-source records with identical weights.
The intensity error from discarding the late source is at most its
amplitude times twice the early amplitude plus its own amplitude.

The numerical lower bounds for individual edge samples remain a
diagnostic. The optional two-coordinate rational checker is preserved
in the local build directory for follow-up. The audited filter results
take the three sample bounds as explicit hypotheses.

The early angular identity is exact. A local-screen asymptotic for
the early component and a bound on the late contribution to the raw
slow-arrival measurement are separate open implications.

```text
python -B experiments/live_slit_late_arrival.py early --box-scale 2
python -B experiments/live_slit_late_arrival.py full --digits 60
```

## Late force attribution and direct detector test

The requested finish line is Young fringes in the direct, matched
far-screen record of `LiveSlits.encounter` at the original step.
The comparison keeps the actual cuts, all live terms and the one
incoming launch. A source-removal readout serves as a diagnostic only.

At `0da00c4`, `SlitSheet.history_is_native` supplies the exact occupied
two-coordinate history. `SlitRetardedSource.exact_reconstruction` and
`SlitLateArrival.exact_screen_intensity_error` reduce a raw screen
comparison to a bound on the late drive. `SlitScreenGate.lit_wall_escape`
gives the actual high-amplitude seed. C19Core remains pinned at
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.

The closest separate provider is `LightDeflection.Escape.accelerate` and
`escape` at LeanLensingDerivation `7b213f2d4e3aaf507a9cb123dd58d34780deb53b`.
It uses step 1/19 and a compact populated two-site release against a
different background. Its weighted area-link estimate supplies the
method for the new screen obstruction. Its constants and finite-peak
argument cannot be imported as results for the extended slit sheet.
The local proof uses the actual step 1/16 and the real C19 sheet, where
the projected bond weights sum to 20. The optical reflection and
paired-load cancellation work in that repository similarly uses
different prepared probes.

The plan is to bind each force to the exact late measured response,
prove or falsify persistent escape from the certified seed, and test
whether frequency selection, symmetry, or removing the area response
alone can give the direct slow-arrival fringes. A bound on the fields
over their full spacetime support and a bound on one time-filtered
detector are distinct claims.

### What generates the late signal

The exact sheet force separates local restoring, local matter density,
reciprocal area, and direct spring contributions. The first three act
as sources in the matched transverse equation with the direct spring
in its retarded propagator. `exact_screen_forces` propagates all three
late source differences from the unchanged lit histories. The
area-removed diagnostic keeps both of the other late responses.

The edge checks at baseline −18 and depth 2 give the following
base-ten logarithms of the absolute forces on the open shot.

| Current layer | Restoring well | Matter density | Reciprocal area | Direct spring |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 24.86 | 10.11 | 50.95 | 40.33 |
| 10 | 543.78 | 147.79 | 573.69 | 437.61 |
| 11 | 6289.25 | 1718.58 | 6341.37 | 4807.65 |

The area term transfers a large disturbance through the aperture edge.
The local well is already very large after that disturbance arrives.
Keeping the original trajectory and removing only its late area
response from the reading reduced the layer-10 logarithmic amplitude
from 48.54 to 37.92. At the depth-6 slow-arrival checkpoint both readings
had logarithmic amplitude about 5.13e18. The high-dynamic-range
implementation reproduced the signs and reported orders of magnitude
of the prior arbitrary-exponent checkpoints at depths 2, 4 and 6.

Lean proves that the unilluminated wall has zero reciprocal area on
every layer. Its solid patch still reaches the previously certified
large χ value. In the lit sheet, the projection estimates bound how
much the reciprocal area and direct spring terms can oppose large
local restoring forces. A field density above half of any proposed
cap of at least 10000 forces a violation of that cap on the next update.
The certified wall patch supplies the large-field seed. The original
lit trajectory therefore admits no uniform field-density cap over
all sites and layers. This argument concerns the exact fixed-step
discrete update.

The detector also has two exact cancellation limits for this geometry.
A mirror subtraction erases the entire even screen record.
The other transverse component vanishes identically, so a fixed
linear polarization analyzer only rescales the measured component.

### Direct slow-arrival screen test

The five-sample tone used the same axial wavelength selection as the
early-source test. The screen was sampled on axis, near the predicted
first dark fringe and at another off-axis location. All live shots
used the original step, launch and wall. The area-removed column is a
readout of the exact source decomposition applied to those trajectories.

| Depth in cubes | On-axis center layer | Log10 raw amplitude | Log10 amplitude with late area response removed |
| ---: | ---: | ---: | ---: |
| 12 | 60 | 7.63e48 | 7.63e48 |
| 20 | 99 | 8.03e83 | 8.03e83 |
| 28 | 138 | 8.46e118 | 8.46e118 |

At all nine sampled screen positions the normalized ratio of the
two-open intensity to the single-opening controls was unresolved
at floating-point precision. The data give evidence of overwhelming
late contamination and cannot resolve a Young profile in the direct
record. The exact field escape theorem also concerns the full history
rather than the value of any one matched time-filtered detector.

```text
python -B experiments/live_slit_runaway.py --edge-check
python -B experiments/live_slit_runaway.py --depths 12 20 28 --area-readout
```

## Matched comparison of the three wall treatments

This coordinate-screen test uses the same projected 3D C19 stencil,
a one-plane barrier, two cuts of width 11 with centers 24 cubes apart,
and one incoming packet. The matched primary input is a compact
narrow-band transverse packet at wavelength 9 and amplitude 0.05.
Its initial support is entirely upstream. The original unit
single-plane pulse is a separate launch control. The screens are
40, 70, and 100 cubes past the wall, with a common finite time-window
detector scheduled using the C19 group velocity.

- The frozen control holds the material Ψ components and the axial χ
  background, while the transverse χ field evolves everywhere with
  its native force evaluated on that background. This is a
  prescribed-background experiment.
- The refined live case retains the original axial wall values and
  material rates. Both fields evolve, and changing the step rescales
  the previous layer to preserve the material rate. Its primary
  matched packet is the same as in the frozen and balanced runs.
- The balanced live case starts from the same material support and
  matter magnitude 22. The static axial χ solve includes the exact
  weighted neighbor spring through each slit edge. The matter phase
  at each site takes its corresponding discrete rotation rate. The
  preparation is evaluated with the complete live two-field update.
  A bulk-only balance is a comparison for the effect of the edge
  force.

Both the direct two-open record and the solid-wall-subtracted record
are evaluated against the corresponding single-opening measurements.
The reported intensity is divided by the sum of the single-opening
powers. The Young comparator uses the C19 carrier direction and has
an ideal bright-center value 2. The comparison uses lattice
coordinates and simulator time. Long-time stability, a fixed-physical-
scale limit, and observer-based calibration remain separate tests.

### Screen results and root cause

The numbers below are measured from the direct screen. An ideal center
has intensity 2 and the first dark fringe is near 0. RMS is the
intensity-profile error against the Young comparator.

| Wall | Step | Screen depth | Center | First dark | Profile RMS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Frozen | 1/64 | 40 | 2.052 | 0.254 | 0.368 |
| Frozen | 1/64 | 70 | 1.972 | 0.107 | 0.197 |
| Frozen | 1/64 | 100 | 1.933 | 0.074 | 0.094 |
| Frozen, larger box | 1/128 | 100 | 1.925 | 0.068 | 0.084 |
| Original live | 1/256 | 100 | 13.180 | 0.002 | 2.735 |
| Original live | 1/512 | 40 | 0.769 | 0.449 | 1.033 |
| Original live | 1/512 | 70 | 13.068 | 0.835 | 2.102 |
| Original live | 1/512 | 100 | 3.090 | 1.029 | 1.235 |
| Edge-balanced live | 1/64 | 40 | 0.992 | 0.549 | 0.586 |
| Edge-balanced live | 1/64 | 70 | 0.961 | 0.487 | 0.719 |
| Edge-balanced live | 1/64 | 100 | 0.922 | 0.471 | 0.828 |

The original live run at step 1/128 exceeded the field threshold at
time 3.859375, before the first screen. At steps 1/256 and 1/512 it
stayed bounded through the 100-cube readout. At 1/256 an alternate
implementation of the same stencil gave center 2.368 and dark 0.006,
while the full-profile error was still 1.084. The two implementations
agreed in short-step checks. Their late point measurements were
sensitive to floating-point evaluation order, and both had large
profile errors. The 1/512 rows use that alternate stencil. At 100
cubes the sealed-subtracted profile still had error 0.711 and the
field addition defect was 0.714. In a separate
transversely uniform sealed-wall check, steps 1/256, 1/512 and 1/1024
stayed bounded through time 51.73. The original wall's runaway depends
on both step size and preparation. Its failure as a clean optical
barrier is visible even on histories without runaway.

The edge-balanced wall stayed bounded through time 51.734375. Its
maximum starting dark χ force residual was 1.66e-11. At the far screen
its sealed-wall amplitude norm was 66.5% of the two-open norm. After
subtracting the sealed shot and renormalizing by the corresponding
single-slit controls, the bright/dark values were 2.000/0.045, the
profile error was 0.092 and the field addition defect was 0.0036.
A bulk-only preparation had comparable leakage, a 0.104 subtracted
profile error and a 0.0098 field addition defect. Solving the edge
balance improves separation and keeps the dark wall quiet, while most
of the leakage remains. Repeating the balanced run with the original
unit-amplitude single-plane launch preserved the same distinction. At
100 cubes its direct values were 0.926 and 0.465. With subtraction they
were 2.010 and 0.041. The wall stayed bounded through that readout.

The exact update explains why balancing changes optical behavior. On
the axial preparation the local small-transverse-χ force coefficient
is the matter density plus the radial well factor. It is 475.78 on
the frozen material and 25.01–34.16 on the balanced plane. In the
latter, the static χ equation forces the same coefficient to equal
minus twice the positive lattice difference of axial χ, divided by
the local χ. In a sealed-wall check, extending the longitudinal box
from 246 to 374 sites changed the balanced 100-cube on-axis tone only
from 0.04149 to 0.04183. The frozen tone in the larger box was 0.00310.
This control distinguishes transmission through the live material
from a periodic return around the box. The area and spring terms
also contribute to transmission. The local coefficient identifies the
lost restoring contrast, and the measured tone quantifies leakage.

This experiment yields a direct-screen Young benchmark on the frozen
wall, and an isolated coherent slit contribution on the balanced
live wall. An optically opaque, freely evolving wall is the remaining
requirement for a comparable direct live result. The numbers are
finite-box numerical evidence on the invariant C19 sheet.

```text
python -B experiments/live_slit_wall_comparison.py frozen
python -B experiments/live_slit_wall_comparison.py frozen --step 0.0078125 --pad 16
python -B experiments/live_slit_wall_comparison.py refined --step 0.0078125
python -B experiments/live_slit_wall_comparison.py refined --step 0.00390625
python -B experiments/live_slit_wall_comparison.py refined --step 0.001953125
python -B experiments/live_slit_wall_comparison.py balanced
python -B experiments/live_slit_wall_comparison.py balanced --setup bulk
python -B experiments/live_slit_wall_comparison.py balanced --launch original
```


## Direct screen with a layered live wall

The previous balanced wall stayed quiet in the dark, but its single
material plane was too transparent. The follow-up keeps both native
fields live. It changes the prepared wall thickness and tests whether
spacing material planes gives better rejection than filling every cube.
The apertures remain two aligned channels of width 11, separated by
24 cubes. The same upstream carrier is launched once in each shot.
The closed, left-open, and right-open preparations supply diagnostic
and normalization controls. The two-open intensity is read directly
before any sealed-shot subtraction.

This finite-grid gate requires bounded material, a measurable carrier
at each opening, sealed tone amplitude below 10% of the two-open norm
on the far screen, and a direct profile RMS below 0.20 at depth 100.
The central normalized intensity must be in [1.7, 2.3] and the first
predicted dark point at or below 0.15. Check the full profile and the
measured minimum as well as those two intensities. Repeat the best
preparation with a finer time step and more boundary clearance.
Off-axis differences and multiple depths are retained. This is a
coordinate-screen test with a carrier-frequency measurement, so it
does not calibrate an internal ruler or take a physical continuum
limit. The wave signal is the native transverse χ component. Young's
curve is evaluated after the native evolution.

The governing lock and specification have SHA-256
`aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76`
and `57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33`.
The update uses the complex Ψ and χ components, the local V3.7
matter and flat χ-density well forces, the reciprocal exterior-area
force, and twice the projected C19 difference as the χ spring. All
four shots use the same centered update and the constants of the
[canonical action](../../../docs/LFM_CURRENT_FRAMEWORK_V40_5.md).
The only preparation changes are the matter support and magnitude,
the resulting spring-balanced axial χ profile, and the matter phase
at its corresponding discrete on-site rate. No field is reset during
the flight. There is no imposed outgoing wave or screen feedback.


### Sealed-wall screening

The transversely uniform precursor screened 43 sealed preparations under
the full live update. The reference was a matter-free run at each
candidate's actual detector position and arrival window. The tone
column is the ratio of carrier amplitudes. The squared-signal column
integrates the measured transverse signal squared in a broader window.
That column is a signal diagnostic and is not an energy flux.

| Matter amplitude | Occupied plane offsets | Carrier amplitude vs. open | Squared-signal integral vs. open |
| ---: | --- | ---: | ---: |
| 22 | 0 | 40.86% | 16.30% |
| 22 | 0, 1, 2 | 23.59% | 5.96% |
| 22 | 0, 4, 8 | 4.00% | 2.25% |
| 22 | 0, 5, 10 | 1.78% | 0.67% |
| 27 | 0, 4, 8 | 0.66% | 0.38% |
| 27 | 0, 5, 10, 15, 20 | 0.052% | 0.024% |

Thickening the solid alone did not reduce transmission consistently.
The best layers were separated by about half the nine-cube wavelength.
That spacing is consistent with reinforcing partial reflections and
destructive forward transmission. The survey selects geometry by its
measured rejection before adding the apertures. It does not measure a
reflection phase or imply broadband opacity.

### Live two-slit readout

Each preparation was measured at depths 40, 70, and 100 beyond its
last occupied plane. These results are at depth 100, at time step 1/64
on the 358×224 invariant sheet. The powers use the two-open run itself,
divided by the sum of the two independently measured single-opening
powers. The direct profile error uses only a mask from the direct
single-opening powers and needs no sealed-shot record. The last two
columns use the full tone vectors. The independent Young comparator
put the first dark point 19 cubes off center.

| Matter amplitude | Plane offsets | Direct center | Direct dark at 19 | Measured first minimum offset | Direct profile RMS | Sealed/both tone norm | Direct field addition defect |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 27 | 0, 4, 8 | 2.045 | 0.028 | 20 | 0.125 | 1.22% | 2.69% |
| 22 | 0, 5, 10 | 1.957 | 0.044 | 19 | 0.106 | 2.95% | 4.05% |
| 27 | 0, 5, 10, 15, 20 | 1.992 | 0.029 | 19 | 0.161 | 0.27% | 7.52% |

All three preparations met the finite direct-screen thresholds. The
five-plane wall transmitted the least through the sealed material.
The three-plane preparation at matter amplitude 22 gives the best
overall profile of these three while retaining the previous one-plane
wall's matter amplitude. Its profile error improved from 0.437 at
depth 40 to 0.188 at depth 70 and 0.106 at depth 100. Suppressing
leakage further was not sufficient to improve the entire measured
fringe curve. The experiment shows that the exact live preparation
can produce a direct Young-like carrier fringe pattern from one
incoming wave and two openings.


Halving the step to 1/128 and extending the longitudinal box from
358 to 390 cubes confirmed the three-plane preparation at matter
amplitude 27. The direct center was 2.04496, the intensity at the
predicted dark position was 0.02777, and the direct profile RMS was
0.12457. The raw power at the predicted dark position was 1.14%
of the two-open central peak power, without any single-opening
normalization. The raw power profile was mirror-symmetric to a
relative norm residual of 3.81e-14. The maximum final axial χ change
was 0.0468 across the shots, providing a direct check that the wall
was allowed to respond.

The same refinement confirmed the original-loading preparation
(amplitude 22, offsets 0, 5, 10). Its direct center and dark values
were 1.95717 and 0.04413, the first measured minimum stayed at 19,
the direct profile RMS was 0.10610, and the sealed/both norm was
2.94%. At the predicted dark location the two-open run alone had
1.77% of its central peak power. The maximum final axial χ change
was 9.85e-5 and the maximum change in matter magnitude was 6.05e-5.
The numerical result passes under both tested step sizes and boxes.
The existing Lean theorems give finite-history transfer and
intensity error identities for their original wall preparations.
The layered preparation's direct screen data here are numerical.

Run the sealed survey and the direct screen with the existing Python
environment. The full-screen runs also used an independently written
compiled evaluation of the same force, tested against successive
NumPy steps before launch.

```text
python -B experiments/live_slit_opacity_survey.py
python -B experiments/live_slit_wall_comparison.py balanced --matter 27 --planes 0 4 8 --axial-pad 112
python -B experiments/live_slit_wall_comparison.py balanced --matter 22 --planes 0 5 10 --axial-pad 112
python -B experiments/live_slit_wall_comparison.py balanced --matter 27 --planes 0 5 10 15 20 --axial-pad 112
python -B experiments/live_slit_wall_comparison.py balanced --matter 22 --planes 0 5 10 --step 0.0078125 --axial-pad 144 --depths 100 --profile
```
## Lean handoff for the layered direct screen

The target is the actual native two-open history at the 390×224,
step-1/128 preparation, with one upstream wavelength-nine input and
a finite local carrier receiver 100 cubes beyond the third plane.
The left- and right-open histories may supply single-slit powers and
phase diagnostics. The target has no sealed-wall subtraction, frozen
field, inserted outgoing signal, or assumed far-screen success.

The owner starts from 0badd0425c5ac687affb409f7c58f512bd80347e and
C19Core c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7.
The closest owner results are `SlitSheet.next_is_native` (real fields,
step 1/16), `SlitLateArrival.exact_screen_intensity_error` (prior
history with an excess readout), `SlitDirectional.angular_young`
(the early angular source), and `Centered.accumulated_error`
(a time-independent symmetric linear operator). The real embedding,
the excess theorem, and the original runaway cannot give this new
complex live history or its direct screen bounds. The C19 bond
enumeration and the intensity perturbation lemma are reusable.
The public refresh hit a GitHub DNS failure. Cached search and local
source inspection provide partial discovery coverage.

First gate is a complex invariant-sheet update with the original
V3.7 area, spring, well and centered step, applied to the measured
geometry and its common initial carrier. Second gate is the receiver
identity and its raw fringe error budget. The finish gate is a bound
on the actual live history or on a rigorously enclosed realization
of it, sufficient for direct bright and dark readings and a spatial
Young-profile error. A floating-point replay or a theorem assuming
that bound cannot pass the finish gate.

### Machine-checked handoffs

`LayeredWall.next_is_native` generalizes the earlier real sheet to
the four complex components used in the layered experiment. It
retains both reciprocal area forces, both χ components of the
spring, the full density well, and the centered time step.
`flight_variational` applies the pinned action's variational
step to every layer. The initial signal is nonzero upstream and
zero on or past the first plane on both starting layers. The
only transverse field entering the screen is the signal from
that shot's own evolved history.

The force-balanced positive axial profile is supplied by
`equilibrium_balanced`. It finds an exact periodic solution in
the interval [7,19] by inverting the increasing local response
and taking a fixed point of the native weighted-neighbor equation.
`equilibrium_dark` then gives the live rotating dark reference.
Neither lemma uses the Newton output as an exact value.

`raw_screen_is_native`, `screen_enclosure`, and
`direct_profile_bound` connect the finite detector to the direct
live history and give the conditional Young error bound. Its
terms are the actual two-open superposition defect and the
actual single-opening phase defect. The sealed history does not
enter those expressions. Neither defect has a rigorous bound
on the complete late flight yet.

### Finite-enclosure diagnostic

The earlier proof used independent rational boxes on consecutive
positions over a short history. A direct reuse loses their time
correlation. Even for the constant free mode its radius update is
`r[n+2] = 2 r[n+1] + r[n]`. Starting at the old rounding scale
of 10⁻⁴⁸, exact integer evaluation reaches a radius of 10⁻⁴ at
layer 116. The late experiment needs over 7,000 layers. Lean checks
the growth obstruction and a separate displacement-and-increment
bound that removes it for the constant free mode.

For the full wall the linear reference operator changes during the
flight. The centered energy identity gains a term involving the
change of operator between updates. The proof keeps that term and
therefore cannot transfer the constant-operator bound unchanged.
A nonrigorous sensitivity check on the unchanged dynamics applied
a 10⁻⁸ axial χ perturbation with periods 17 and 19 on the two
coordinates to both initial layers. At the original time step the
far-screen center and dark intensities moved by 4.74e-11 and
1.24e-11, respectively, with the minimum still at offset 19.
This checks one disturbance direction and supplies no bound on all
field or truncation errors.

The exact end gate is an error enclosure on the raw detector or its
local complex samples for the whole live flight. Example sufficient
bounds on the tone amplitudes at offsets 0, 18, 19, and 20 are the
targets in `raw_minimum_from_enclosures`. At the tested resolution
the numerical amplitudes were about 0.06894, 0.01100, 0.00918,
and 0.00974. Those numbers motivate the targets. They are not used
as facts in Lean. A separate error budget compares the actual
two-open and single-open histories with Young's angular law.

## Full-flight certificate repair

Preflight target is the unchanged 390×224 periodic sheet at step 1/128,
matter amplitude 22 on planes 60, 65 and 70 with the two prepared cuts,
and a single upstream amplitude-1/20 wavelength-nine packet. Use all
7,015 updates and its own complex receiver at depth 170. The raw minimum
and profile gates cannot use a sealed history, an inserted outgoing
wave, a modified force, or an assumed screen budget.

Owner pin for discovery is 80c7cf0. C19Core remains
c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7. The existing
`equilibrium_balanced` selects the positive periodic axial root, while
`screen_enclosure` transfers sample errors once supplied.
`Centered.energy_step` uses a fixed symmetric operator, and
`changing_reference_energy` shows why the illuminated problem needs
one additional varying-operator term. The cached local equivalents
from LeanDirac at 50fb939b16 concern the homogeneous linearized sector,
so they cannot supply the full nonlinear error here. The workspace
preflight and local lookup were attempted. Public refresh hit GitHub
DNS failure. Public coverage remains incomplete.

First bind the approximate initial wall to the exact equilibrium by
comparison with rational lower and upper force barriers. Then replace
the independent trajectory boxes with a backward receiver calculation.
The certificate must include the forward defect, backward defect,
and nonlinear error. A run using ordinary floating point can test
the proposed budget and localize what still needs proof. It cannot
by itself close the direct fringe gate.

### Checked initial wall comparison

`axial_comparison` takes the largest difference over the finite
periodic tile. At that site the positive C19 difference cannot lower
the residual, while the local axial force is strictly increasing
through the interval [7,19]. This proves uniqueness among periodic
roots in that interval and sandwiches the exact equilibrium between
any proposed lower and upper force barriers. `axial_scaled_force`
clears denominators using the same well and spring.
`flight_representative` carries the two periods through the
illuminated centered recurrence, including the reciprocal terms.

An external exact-integer check evaluated every cell in the both-open
and each single-open startup. The uniform dyadic barriers at scale
2^44 have radius 2^-28. The repair proposes a spatial correction
using the axial Jacobian and verifies the two resulting forces
with exact integers at scale 2^51. Maximum radii were 8.738e-10
for both-open and 8.615e-10 or less for both single-open roots.
The sparse solve proposes the shape. Exact force signs decide
acceptance. The finite integer evaluation is an external diagnostic,
while the comparison and clearing-denominators theorems are checked
in Lean.

### Backward receiver error

`raw_error_quadratures` expands the real and imaginary errors of
the same unsubtracted weighted tone. `receiver_error_identity`
then telescopes the centered recurrence in time. Its rhs consists
of the correlated seed term, the forward computational defect,
the backward computational defect, and the nonlinear force
remainder. The recurrence remains exact V3.7. The backward
calculation assigns weights to errors and never changes the
physical flight or produces a different screen.

The numerical diagnostic used all 7,015 updates for the native
both-open history and the same receiver. The linearization passed
an independent finite-difference test and a real adjoint-pairing
symmetry test. Direct screen tone magnitudes and the larger
quadrature's sum of absolute backward weights were

| Offset | Raw magnitude | Sum of absolute weights |
| ---: | ---: | ---: |
| 0 | 0.06893964242 | 2.324452e7 |
| 18 | 0.01099568973 | 2.362876e7 |
| 19 | 0.00917956697 | 2.367687e7 |
| 20 | 0.00973656934 | 2.372638e7 |

The correlated sensitivity to the same initial χ radius perturbing
the two starting layers was 0.01764 or less per quadrature.
Independent position boxes discard this cancellation. The full
reversible reconstruction returned to the starting layer within
2.86e-10 in the largest component. The checkpoint replay tests
this numerical reconstruction against stored forward frames. With
checkpoints every 1,024 updates the final return error fell to
1.87e-11, and the dark receiver's weight totals agreed within 2e-7
in absolute value.

An operation-level binary64 roundoff model for the observed field
bounds gave 2.51e-14 per real coordinate per update. A separate
336-coordinate test compared a native update directly against
exact rational arithmetic and found a maximum defect of 6.64e-15.
Combining the illustrative roundoff ceiling with the computed
backward gains gives at most about 6.0e-7 per quadrature in the
linear diagnostic. The dark tone's margin to 0.0093 is about
1.20e-4 in amplitude. These calculations are not verified
enclosures on the trajectory and the gains.

Walking backward does not bound the forward nonlinear remainder.
`well_density_remainder` bounds curvature in the native density
well. `tube_from_green` proves that verified linear response
bounds, plus the local nonlinear curvature and defect budgets,
would keep the exact nonlinear trajectory in its tube by
induction. The required full-sheet forward response bound and a
rigorous check of the backward defect are still open. In a test
of the occupied site's principal matter block, lab-frame
stiffness changed by about 175 per layer, relative to a lower
stiffness of about 541. Co-rotating the local block removed that
fast variation, giving a constant recurrence, but left a
neutral shear and does not bound the spatially coupled illuminated
problem. The direct far-screen theorem remains open.

```text
python -B experiments/layered_wall_initial_enclosure.py
python -B experiments/layered_wall_initial_enclosure.py --local
python -B experiments/layered_wall_adjoint_probe.py 0 18 19 20
python -B experiments/layered_wall_adjoint_probe.py 19 --checkpoint-stride 1024
```

## Direct fringe margin certificate

This check starts at owner d982131 with the same C19Core pin
c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7 and the same
390×224, step-1/128 flight. The raw receiver uses the one
illuminated both-open history. No slot is populated downstream.
The acceptance gate is unconditional positivity of the three raw
power margins, namely center/50 minus dark, left neighbor minus
dark, and right neighbor minus dark. A successful finish has to
bound their errors through the 7,015 steps of that same history.

The closest compiled declarations are `receiver_error_identity`,
`tube_from_green` and `raw_error_quadratures` in d982131, together
with `raw_minimum_from_enclosures` in the same revision. The first
three are conditional on a checked live trajectory budget, and the
last takes separate tone enclosures. The signed power margins can
retain cancellation across simultaneously sampled positions. The
local discovery search also suggested the lensing phase and
shared-shear theorems at 7b213f2d4e, whose optical comparison
uses different initial data and supplies no certified forward
bound for this wall. The workspace preflights were run. The
public refresh was blocked by GitHub DNS.

Use the same forward flight and inject the derivative of each
of the three power differences as a backward receiver. Compare
with treating the two participating tones as independent. Then
check whether the nonlinear defect and dark-tone residual fit
the remaining margins. Floating-point estimates are diagnostics.
The exact result must use the native force and a proved error
bound rather than the observed fringe as an assumption.

### Tested signed bounds and repaired arithmetic

Lean proves `margin_error_exact` and `dark_from_signed_errors`.
The error in each raw power difference is its signed linear
variation plus a difference of squared tone errors. Only the
dark receiver's squared error can make any of the three margins
smaller. The neighboring and center samples all come from the
same flight.

The full run and its backward calculation used every update.

| Raw comparison | Numerical power margin | Joint absolute-coordinate gain | Separate gain divided by joint gain |
| --- | ---: | ---: | ---: |
| Center divided by 50 versus dark | 1.07890e-5 | 4.40535e5 | 2.26 |
| Offset 18 versus dark | 3.66407e-5 | 2.55727e5 | 7.46 |
| Offset 20 versus dark | 1.05363e-5 | 2.33732e5 | 7.67 |

The largest linearized gain for a shared axial startup error
was 3.25e-4. The numerical defect budget that would use half the
tightest power margin is 1.22e-11 per real coordinate per step,
using the measured joint gain. The earlier roundoff model is about
2.51e-14 in the same units. This comparison does not include an
enclosure for the approximate backward trajectory or for the live
nonlinear remainder.

The compensated replay uses an increment state to avoid forming
each new increment by subtracting nearly equal positions.
`native_increment_step` proves exact equivalence to the native
centered update before rounding. Compensating both the position and
increment additions changed the dark complex tone by 4.28e-15.
The maximum change across the four complex tones was 3.60e-14 and
the maximum χ axial change anywhere in the replay was 1.65e-9.
These compare computed histories and place no certified enclosure
around the exact solution. No blocked-wall history was evaluated.

### Root cause and the remaining rigorous bound

Retaining the increment alone does not solve the interval
wrapping. `absoluteRadii_growth` proves exponential growth for
the signless comparison, and `absolute_budget_exceeds_allowance`
shows that even a radius starting at 2^-53 exceeds 1/4000 by
layer 161 under a comparison stiffness smaller than the occupied
matter block's. This is a failure of that enclosure algorithm.
It gives no lower bound on the actual dynamics' growth.

`rotate_onsite_derivative` and the two co-rotating balance theorems
separate the physical angular increment from the stiff radial
motion in the principal matter block. `local_neutral_shear`
checks its linear phase drift. The spatial and reciprocal forces
remain explicit loads, and retaining those terms is required for
the full flight. `well_product_remainder` now bounds the actual
complex χ well-force remainder. For an axial χ magnitude bounded
by 19 it gives 3832 times the squared field error in the stated
small-error interval. Applying the old `tube_from_green` to the
full spatially coupled and illuminated update still requires a
checked growth bound for that update. The standalone well bound and
the signed margin estimates do not supply such a bound. The full
direct theorem remains open.

```text
python -B experiments/layered_wall_margin_probe.py
```

### Rotating frames and the spatial load

The local co-rotation leaves a weighted leapfrog with a skew term.
The existing reference at d982131 handles the unweighted energy
without that term. The weighted identity below reuses the same
centered energy argument and adds the exact native phase factors
on the eight projected C19 bonds.

As a diagnostic over all 7,015 updates, the largest one-step change
in the principal matter Hessian across the occupied cells fell from
175.359 in the laboratory coordinates to 4.27e-6 in sitewise native
co-rotation. `gauge_bond_expand` proves where the fast phase goes.
The neighbor terms receive the exact relative phases. The skew
term does no work in `weighted_energy_step`. When the stiffness
varies, `weighted_energy_drift` retains its additional spatial work.
An estimate of that work is essential before using this identity
to enclose the illuminated trajectory.

The next diagnostic used the same settled wall as the reference
and varied only the coordinate frame. Full sitewise co-rotation
leaves a maximum weighted neighbor drift of 0.9435 for one
update in the transformed operator. Extending the wall rotation
as a common vacuum phase reduces this to 0.00354 while making the
minimum principal vacuum stiffness −304.25. Clipping the frame
angles at each bond to a difference of 0.015 reduces the drift to
0.1964 and keeps the principal stiffness nonnegative to roundoff,
at the cost of a remaining local matter drift of 45.18. These are
measurements of operator terms, independent of the choice of screen
detector. They supply no rigorous majorant for the coupled error.
`phase_tradeoff` locates the obstruction for scalar rotation angles
that stay below the preferred vacuum angle. As the preferred angles
separate, the wall must retain a local lag or the bond must carry a
relative phase. The exact nonlinear error budget for all 7,015 updates
remains open.

### Direct enclosure using the full native force

The next attempt keeps the previous two field layers in position and
increment form and treats the complete neighbor force as a single
perturbation. It uses the exact V3.7 normalized sheet and the original
7,015-step receiver with one upstream packet. A checked high-precision
replay is a way to test a conservative bound without assuming the
observed dark fringe. The pass gate is three positive raw margins
after enclosing startup, force evaluation, all forward updates and
readout. A sealed trace, prescribed outgoing wave, modified wall,
or assumed exact trajectory bound cannot discharge that gate.

At `405ece9dd18abb191af0617c01cb8f810e6ebbb3`, the closest providers
are `native_increment_step`, `well_product_remainder`, `tube_from_green`,
`weighted_energy_drift`, and `dark_from_signed_errors`. The existing
Green theorem assumes a bound for the linearized coupled evolution,
and the rotating identity leaves spatial work explicit. The earlier
`absolute_budget_exceeds_allowance` excludes enough precision from
ordinary double precision for the independent absolute comparison.
The present route uses a precision-dependent enclosure of the full
force, including both area terms and the direct spring, with only
reference trajectory caps checked in a replay. The Lean pin is
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The default and dedicated
workspace `before` checks hit registry coverage gaps. Local source
discovery still found the axis and frequency results, whose free
wave hypotheses differ from this coupled wall. Public refresh was
blocked by GitHub DNS.

The action lock SHA-256 is
`AA0C54A4ADB7A4CC34732A7F4ED6F0C84DC24C1792CDFC629B66CB1DA963BC76`.
The governing specification SHA-256 is
`57B5EFB0C7A2121D3C7C0F8BDF1DB5F8D5D82B0E47B166C90DDED42C4A61CB33`.
The four projected components and both governing forces are
explicit in [the exact step](LeanYoungInterferenceDerivation/LayeredWall.lean).

Lean proves that, within the specified field caps, the complete
force changes by at most 10,000 times the maximum complex field
error. In particular, each projected neighbor load has weight
sum 20 and difference norm bound 40. The force theorem also
includes the reciprocal area terms and the sixth-power density
well. The exact trajectory is admitted to the caps by induction
from the reference trajectory's stricter caps and the established
error at that layer.

`flight_budget_7015` bounds the error in each stored complex
component by 2^-53 if the launch and local defects meet the
specified 2^-8400 precision budget. The raw detector amplifies
that field error by less than 7016/128, and
`raw_dark_of_replay` proves all three strict dark-fringe
inequalities from four finite-replay amplitude bounds. The theorem
does not take the numerical values of the exact detector as
hypotheses. Its premises are a rounded reference history, bounds
on its defects and the four reference readings. The 8,400 bits
are sufficient for this conservative estimate, not a lower bound
on the precision needed by other methods.

Exact integer force signs checked the original both-open axial
startup to radius 2^-640 at 704-bit storage after 23 refinements.
A separate 8,400-bit
integer backend run updated the complete 87,360-site setup once
from a diagnostic double-precision launch. The rounded update
agreed with the double-precision update within 3.56e-15. A
small fully complex control compared all 96 real outputs of the
integer kernel against independent rational forces. Each was
within a half unit of the exact result. The kernel removes large
power-of-two factors before integer division and uses shifts for
the explicit dyadic scalings. The measured raw kick time for
one 8,400-bit update was around 56 seconds with this Python
backend, implying roughly 109 hours for 7,015 kicks at that rate.
This is a runtime projection, based on one step.

The full fringe proof still needs the seed enclosure at the
required precision, a complete verified replay and enclosed
reference detector values. The integer probes above do not
discharge these hypotheses. The raw 1.77% power result remains
numerical.

```text
python -B experiments/layered_wall_initial_enclosure.py --precision-bits 704 --target-bits 640 --refinements 32
python -B experiments/layered_wall_dyadic_probe.py --bits 8400 --updates 1
```
