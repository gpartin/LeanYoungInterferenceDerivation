# Young fringes at a fixed measured scale

The requested result concerns one upstream packet and the same three live
material layers with two aligned openings. The cube variables remain the
complex V3.7 Ψ and χ fields with their centered evolution. The detector
combines complex carrier readings from one both-open history before taking
power. The optical comparison is a Young fringe factor times a nonzero
single-aperture envelope, with any finite-distance approximation accounted
for separately. A sealed, single-slit, or prepared outgoing history does
not enter the raw detector.

## Discovery and proof gates

The owner revision at discovery was `1506f3c`. The pinned C19Core at
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7` provides
`full_vector_convergence`, `full_vector_rate`, and `vector_block_error`
in AreaConvergence. Both V3.7 rows and the area term are present.
The rate requires independent Taylor bounds for the channels and a
uniform bound on elapsed native time. The transport time across a fixed
measured screen distance grows in native ticks as the mesh shrinks.
`periodic_twoChi_slow_phases` and `sample_fixed_measured_time` give
measured-time limits for their exact periodic carrier families.
These families have no localized incoming packet or material interface.
`Sampling.sampled_residual` and the outgoing-screen certificates at the
owner pin apply to the free transverse exterior or prepared data.
`SlitDirectional.causal_aperture_split` uses a short-time blocked-shot
subtraction and cannot serve as the raw detector.

The required `before` searches were run in the default and registered
workspaces. Missing registry checkouts are a coverage gap. Cached local
discovery matched the named Core phase result and axis and optical
references. Public refresh failed because GitHub DNS was unavailable;
the comparison uses the local pinned commit and does not infer public
absence. The action lock and specification are the same as the hashes in
[the earlier certificate](SLIT_FAR_FIELD.md#direct-enclosure-using-the-full-native-force).

The next gate is a family of exact native histories with material layer
thickness, openings, wavelength, launch envelope and screen distances
held fixed relative to the incident phase pitch. In the coordinate
diagnostic, a refinement factor multiplies the number of sites across
each of those distances. The incoming pitch and temporal phase set the
candidate wavelength and clock on the same carrier. A separate internal
clock/ruler transfer is needed to claim measured units beyond those
carrier ratios. The aperture-edge response must follow from native
preparation and live propagation. The limit must retain its raw exterior
field, including wall leakage. Neither a smooth field across a sharp
edge nor two phase-matched outgoing waves may be assumed to pass that
gate. Coarse-grained weak estimates are the proposed repair.

## Fixed-geometry control

One run reproduced the original coordinate screen. In the second, each
original length was represented by twice as many cells, with the wall
balanced anew using the same axial spring equation. The carrier wavelength
was 9 and 18 cells respectively, the slit separation 24 and 48 cells,
and the wall-to-screen distance 100 and 200 cells. The same native time
increment and local amplitude were used. Carrier demodulation and
spatial averaging preceded taking power. No reference run was subtracted.
The ramp in cell count was applied to wall thickness and plane spacing as
well as to the screen geometry.

The same local launch can also be prepared with a density-preserving axial
companion. Its upstream transverse sample is unchanged. The axial value
is the positive square root that keeps the total χ density equal to the
prepared background at launch. This preparation tests the independent
restoring contribution of adding a transverse field on top of an
unchanged axial field. It leaves the material state exactly the same.
It is a second preparation, not a projection enforced during the flight.

| Grid | Native updates | First raw minimum | Minimum / center power | RMS to optical comparison |
| --- | ---: | ---: | ---: | ---: |
| 390 × 224 | 7,015 | 19 | 0.01773 | 0.04054 |
| 780 × 448 | 14,030 | 19 | 0.01136 | 0.02124 |

The twofold row uses a centered detector footprint with half weights at
its two edge samples. An earlier one-sided placement gave an apparent
minimum at 20. Centering restored left-right symmetry of the measured
profile to 2e-14. The RMS comparison over offsets −40 through 40 uses a
fixed width-11 diffraction envelope and the two geometric path lengths
to the screen. It is a comparison to the optical prediction, not a fit
or a premise of the native update. Two mesh values do not prove a
limit. The density-preserving launch gave 0.01772989 at the first
minimum on the baseline grid, compared with 0.01772990 for the original
launch. This removes one possible launch artefact at this tested scale
without resolving the long measured-time wall problem.

Direct exit traces were also measured from the original both-open
history. At depths 71 and 75 the tone outside the two aperture
footprints had 18.7% and 33.1% of the full exit-line norm. The
corresponding projected contributions at the first dark direction
were only 0.76% and 0.55% of the on-axis amplitude. The translated
aperture mismatch contributed 0.87% and 0.74% in those units. Spatial
power outside an opening includes diffraction after exit. These
numbers do not identify it all with wall transmission. They motivate
carrying the complex detector projection through the estimates.

At twice the resolution the outside norm fractions at the same exit planes
rose to 20.6% and 36.7%. Their projections at the first dark direction
fell to 0.013% and 0.30% of the on-axis amplitude. The translated mismatch
at that direction was 0.83% and 0.54%. This distinguishes cancellation in
a particular direction from small spatial amplitude everywhere.

## Lean continuum handoff

`FixedScaleWall.exists_equilibrium` selects a force-balanced periodic
axial startup at every resolution. `flight_is_native` embeds the four
complex sheet components into the exact V3.7 evolution and
`no_outgoing_seed` verifies the upstream-only signal. The mesh pitch
tends to zero while the baseline and screen depth ratios in the incident
carrier chart stay fixed. The native startup uses the full lattice
spring. No smooth interpolating wall is an input.

`sharp_front_has_interface_term` proves a uniform obstruction to treating
the wall as a globally smooth sample. At the two neighboring cells on
opposite sides of the first front, the axial jump and both spring loads
cannot all tend to zero. This follows from the different on-site forces
of the material and vacuum and the same live axial balance. It explains
why the smooth-reference Core theorem cannot simply be applied across
the wall, without implying a fault in the equations.

`coarse_chi_from_core` applies Core's vector averaging bound to the
transverse detector component. `coarse_area_correlations` uses Core's
block product identity to retain both within-block correlations. The
periodic bond identity moves the C19 spring onto a smooth test without
requiring smoothness of the actual field. Moving the reciprocal area term
in the same way yields a test multiplied by the live Ψ field, so the
interface contribution remains in `weak_signal_force`.

The raw exit line, both aperture patches, and the screen are sampled
from the same exact history. The translation phase then gives the
Young factor in `raw_power_from_aperture_limits` if the propagation
discrepancy, phase-weighted aperture mismatch, and outside contribution
tend to zero and the aperture envelope has a limit. These are independent
proof obligations about the observed field. The finite-range bound
`finite_screen_power_error` keeps the propagation discrepancy explicit
for a screen at fixed distance. Mesh refinement by itself does not take
the far-field limit. The missing closure is the native interface-to-screen
propagation estimate on the growing number of updates, including the
finite-distance term, and limits of the two weighted exit errors. No
8,400-bit flight assumption appears in this route.

## Exact exit-to-screen representation

The step-one gate is an identity for the existing single-packet
both-open history at every refinement. It must reproduce the raw complex
screen reading with the actual C19 spring bonds across the exterior
boundary, the local matter and restoring-well loads, and the reciprocal
area load. Every input to the representation must come from that one
history. No matched shot, prescribed outgoing data, free-exterior
assumption or fitted optical phase may discharge the gate.

At owner revision `06c2c68`, the closest local results are
`SlitRetardedSource.exact_reconstruction` and
`SlitLateForces.exact_screen_forces`. They use real component loads
from a different launch and a sealed-run subtraction.
`FixedScaleWall.flight_is_native`, `no_outgoing_seed` and
`FixedScaleScreen.coarseRecord` are the complex same-wall providers
for this step. The pinned C19Core remains
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The exact complex force
already appears in `LayeredFlightBudget.exact_force_step`. The missing
handoff is the raw boundary-driven exterior representation on the
increasing number of samples. The default and registered workspace
discovery checks were run. Cached local search found matched
boundary-flux and optical controls, with distinct observables and
assumptions. Public refresh could not resolve GitHub DNS.

Restrict the existing signal after depth 71 in the incident carrier
chart. The response operator uses the same V3.7 spring on the
restricted field. Every link crossing the cut gives its actual
neighbor value as a boundary drive, including any crossing at the
periodic seam. The matter, restoring and area forces are evaluated
on the complete evolving complex fields before restriction. The
initial exterior signal is zero by the original upstream seed
theorem. Causal propagation of these four drives gives the
coherent measured screen, before power is taken.

Let `P` be the exterior indicator and `L` the positive projected
C19 bond load. In `ExteriorScreen` the stored exterior observable is
`u = P v`, where `v` is the transverse χ component of the original
history. Its centered update uses its own two preceding layers and
the following exact acceleration:

```text
-2 P L(u)
+ 2 P(x) sum_neigh w_xy (1-P(y)) v(y)
- P rhoPsi v
- P well(rhoChi) v
+ P (2/361) conj(Psi_axial) L(W)
```

The weights are the projected native C19 weights. The cut term has
support only on crossing bonds. For the periodic tile it includes the
seam. The exterior's two starting layers are zero. The response is a
finite sum of the past four sources propagated by powers of the exact
centered spring update. Each source uses the actual live fields at
that layer. In particular the area force retains the product of Ψ and
the full area load before averaging.

`raw_screen_from_live_forces` applies the same complex receiver
weights to these contributions before taking the power in
`raw_power_from_live_forces`. The footprint and time window are the
centered ones from the numerical fixed-scale probe. The detector
is 100 carrier-chart units from the last layer center, or 100/9
incident wavelengths at every resolution. `cuts_agree` proves
that choosing the exit at 71 or 75 gives the same total screen
amplitude. A cut at either depth still uses the interaction terms
in its exterior. This identity explains what a propagation limit
has to control. It supplies the exact interface-to-screen formula
and does not yet establish existence or values of the continuum
source limits.

`raw_limit_retains_each_contribution` records the continuum handoff
without assigning any surviving term a zero value. If the individual
complex source contributions have limits, the screen power tends
to the power of their coherent sum. The locked action and existing
axial preparation remain the inputs throughout.

```text
python -B experiments/layered_fixed_scale_probe.py --scale 1
python -B experiments/layered_fixed_scale_probe.py --scale 2
python -B experiments/layered_fixed_scale_probe.py --scale 1 --density-preserving-launch
python -B experiments/layered_fixed_scale_probe.py --scale 1 --exit-probe
python -B experiments/layered_fixed_scale_probe.py --scale 1 --transfer-probe
python -B experiments/layered_fixed_scale_probe.py --scale 1 --broadband-probe
```

The transfer diagnostic propagates the entire complex exit tone with the
free outgoing C19 dispersion at the incident frequency, including
evanescent Fourier components. It inserts no aperture amplitudes,
equates no left/right traces, and retains the finite propagation distance.
At the original resolution the depth-71 exit reconstruction gave 1.729%
at offset 19 versus 1.773% in the native screen, with a profile power RMS
discrepancy of 0.02156. The depth-75 reconstruction gave 1.642% with RMS
0.02349. This tests a propagation candidate. It does not bound exterior
backscatter, residual nonlinear forcing, or the carrier-window error.
At twice the resolution the same reconstructions gave 1.435% and 1.327%
versus 1.136% in the native screen, with profile RMS discrepancies of
0.02519 and 0.02577. The tested one-frequency reconstruction error did
not fall with refinement.

The broadband check propagated the complete recorded exit history with
zero time padding, then applied the same native screen window. It
predicted 1.803% at offset 19, versus 1.773% in the native history,
with RMS 0.02305. Resolving the carrier bandwidth preserved the fringe
but did not remove the profile discrepancy. A proof must still account
for the departure from a free outgoing exterior and the finite detector.

## Step 2. Survival of the screen sources

Discovery at `85f6553` identified `ExteriorScreen.native_signal_step`,
`raw_screen_from_live_forces`, and `cuts_agree` as the same-history
providers. The C19Core pin is `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
`FixedScaleWall.sharp_front_has_interface_term` excludes treating the
wall as a smooth profile through its material edge.
`Refinement.residual_stability` treats translation-invariant propagation
on a periodic torus, while the screen propagator restricts the spring
to a cut exterior. The C19Core smooth-reference convergence bounds
also require regularity estimates for a reference. Those estimates
have not been established for this illuminated wall over a fixed
carrier-scale interval. The workspace preflight reported missing
checkouts and the public refresh could not resolve GitHub. The
registered local inventory scan and declaration impact check ran.

The gate is a zero or nonzero limit for each complex contribution at
the fixed depth-71 cut and unchanged detector. The total alone is
independent of the cut. The audit permits retarded propagation of
sources read from the actual shot, and excludes frozen wall fields,
injected outgoing waves, and subtraction of a sealed-wall shot.
Independent grid evaluations are diagnostics. A zero measured at
one resolution or the pointwise disappearance of a force is
insufficient to certify its integrated screen limit.

`ScreenSourceLimits.raw_drive_as_measured_impulses` rewrites the
unchanged detector in measured units. Each exterior force is divided
by the square of the carrier-chart pitch, and every centered spring
impulse carries the compensating factor. The impulse uses the
actual detector weights and all earlier source times.
`raw_drive_vanishes_of_received_variation` gives a sufficient
criterion using the propagated contributions. It need not be
necessary because complex terms can cancel.

`measured_bulk_force_norms` derives the three force scalings before
reception. The matter load contains the full Ψ density, the restoring
load contains the fifth power of the total squared χ density defect
from 361, and the area load contains the actual product of Ψ with the
C19 area bond load. Each is divided by pitch squared. Even an axial χ
magnitude of 19 leaves a restoring load proportional to the eleventh
power of the transverse magnitude. Also, the exact native
update can generate Ψ at a previously empty site through the area
load. A zero exterior Ψ seed cannot justify dropping the matter and
area terms throughout the flight.

The alternative to estimating the local restoring coefficient from
site amplitudes is the exact χ radial and tangential split. The
tangential equation cancels the two common on-site coefficients.
The radial equation retains them and relates them to changes in total
χ density, squared temporal and spatial χ increments, and reciprocal
area work. This explains why convergence of a coarse χ density alone
cannot remove the restoring term. The corresponding joint limit of
these quantities for the illuminated wall is still required.

The diagnostic runs the original live history and propagates its four
sources forward through the exact exterior spring in floating-point
arithmetic. It sends no signals back into the native history. The
raw screen and source sum are compared as complex numbers. A
disagreement would indicate a problem in the attribution algorithm.
The comparison does not bound the native history's discretization or
prove its continuum limit.

```text
python -B experiments/layered_fixed_scale_sources.py --scale 1
python -B experiments/layered_fixed_scale_sources.py --scale 2
python -B experiments/layered_fixed_scale_sources.py --scale 1 --cut 75
```

The center amplitudes below are magnitudes divided by the raw center
amplitude of the same shot. Individual complex amplitudes add with
their phases, so these ratios are not shares of screen power.

| Grid | Cut | Crossing bonds | Matter density | χ restoring | Reciprocal area |
| --- | ---: | ---: | ---: | ---: | ---: |
| 390 × 224 | 71 | 1.00918 | 6.34e-11 | 0.05941 | 3.49e-11 |
| 780 × 448 | 71 | 0.99990 | 6.05e-14 | 0.01942 | 3.78e-14 |
| 390 × 224 | 75 | 0.99965 | 7.81e-18 | 0.00539 | 1.99e-19 |

The sum agreed with the native complex readout within 1.43e-15 at
offsets 0, 18, 19, 20 and 32 in all three runs.
At offset 19 the restoring amplitude was 12.9% of the raw amplitude
at the first resolution and 4.15% at twice the resolution, both at
cut 71. Both Ψ-dependent contributions at the finer resolution are
near the scale of the numerical reconstruction agreement.

### Step 2 scope review

The crossing-bond term dominates the tested screen amplitudes and the
restoring term shrinks when the grid is refined. At the coarse
resolution, moving the cut outward sharply reduces the separately
propagated restoring term without changing the raw readout. Part of
the interaction has entered the departure trace at the later cut.
These observations do not certify that an individual limit exists.
The missing implication is uniform control of the propagated native
sources at cut 71 over the full interval as the pitch shrinks,
including weak limits of the radial density and increment balance.
The stage remains open for the requested zero/nonzero classification.

### Density balance at the same receiver

Discovery starts at `bae9128dcadfd90db88d5371c353bc8a257ee60e`
with the same C19Core pin `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
The providers are `ScreenSourceLimits.native_chi_density_step`,
`ExteriorScreen.driveRecord_add` and `raw_screen_from_live_forces`.
The launch uses the two original `FixedScaleWall.start` layers and
`FixedScaleWall.AxiallyBalanced`. The balanced dark preparation only
balances the axial field. Its definition does not balance the extra
density of the incoming wave. The Core smooth-reference convergence
route requires a common reference over the interval and cannot
assume the launch has that regularity.

The pass gate is a zero or nonzero limit for each of the four original
contributions at the fixed depth-71 cut and carrier-scaled screen.
Use the density balance with the complex transverse χ readout to
replace the local potential load by signed density differences,
squared increments and reciprocal area work before the receiver is
applied. Analyze the original launch for any rapid density response
that remains as measured time steps shrink. No independent source,
frozen wall, altered launch or matched-shot subtraction enters this
gate. A finite-grid identity, a conditional limit or an initial-time
obstruction alone cannot pass the full screen gate.

The receiver's temporal transfer uses `ExteriorScreen.causalSum` and
`ScreenSourceLimits.raw_drive_as_measured_impulses`. Move the centered
second difference off the density and onto the exact retarded test,
including its live signal-to-density multiplier. Carry both boundary
terms through the summation so the launch contribution can be checked
from the original upstream seed.

The dark preparation also has a separate static estimate. Use the
exact `FixedScaleWall.AxiallyBalanced` relation in material-free
squares and a quadratic barrier on the native C19 stencil. The
comparison argument in `LayeredWall.axial_comparison` is for the
original fixed tile. The new barrier needs increasing material-free
radius and addresses the initial axial coefficient only. The
illuminated χ density balance remains the source of the live load.

`ScreenDensityLimit.raw_screen_from_weak_density` retains the
crossing-bond and direct reciprocal-area amplitudes. It replaces the
sum of the matter and restoring amplitudes with a test of the native
χ density balance. The complex multiplier is the transverse χ
component divided by the total squared χ density, restricted to the
original exterior. At zero density both potential loads vanish
exactly. The signed balance contains the second time difference and
C19 bond load of total density, squared time and bond increments,
and radial area work. Time summation by parts moves the centered
differences onto the carrier-weighted retarded test including the
live multiplier. The original upstream-only seed eliminates the
initial exterior flux. The terminal term is retained. All inputs use
one live wall and one incoming wave.

The exact launch changes the squared χ density by (1/400) at the
center of the one incoming packet. `no_continuous_launch_reference`
proves that the two axial samples at launch and one measured time
step later cannot both approach any continuous reference at launch.
The proof uses a positive mesh-independent native kick bound of
about 4.61e-28. This tiny bound is enough to rule out that specific
strong convergence argument. It is upstream of the wall and says
nothing by itself about the weak screen limit.

Run the `--density-balance` option of
`experiments/layered_fixed_scale_sources.py` to read the five signed
pieces of the potential pair from the same history. Their complex
sum can be compared with the original matter-plus-restoring pair.

| Potential-balance piece | Center amplitude at 390 × 224 | Center amplitude at 780 × 448 |
| --- | ---: | ---: |
| Density time difference | 4.07e-6 | 6.67e-6 |
| Density C19 bond load | 3.16e-3 | 1.17e-3 |
| Temporal strain | 1.50e-6 | 1.28e-6 |
| Bond strain | 9.48e-4 | 5.16e-5 |
| Radial area work | 3.80e-12 | 2.92e-15 |

These are magnitudes of complex amplitudes in the original
detector units at cut 71. The signed sum matches the original
potential pair within 5.69e-16 across all five sampled offsets.
The density C19 bond load is the largest piece on both grids.
Its amplitude falls with refinement, while the temporal density
piece grows slightly and stays much smaller. These finite runs
give no vanishing or nonzero limit.

`DarkExteriorDecay.dark_well_vanishes_at_screen` proves that the
axial restoring coefficient of the balanced dark startup goes to
zero along the full refinement family at the screen, even with
the inverse-pitch-squared scaling. The barrier is applied twice.
The first application shrinks the cap on a material-free inner
square. The second uses that smaller cap to bound the scaled
fifth-power force. This result concerns the initial axial profile
at the screen row, before illumination affects it. It cannot
discard the restoring signal produced during propagation.

The exact balance fixes what would be needed for the original
four-way classification. The signed propagated density and strain
terms, their receiver weights and terminal flux, and the live
crossing-bond trace must have controlled limits. The individual
matter and direct reciprocal-area limits also need estimates from
the native illuminated state. The strong limit at launch is ruled
out as a proof route. The signed weak receiver route is open.

### Stability of the exterior receiver

Discovery starts at `ed87a240adeacd86278671bb142e17d4cd48e6f4`.
The C19Core pin remains `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
`Centered.sqrt_energy_step` controls centered forcing under a
symmetric, positive, CFL-bounded operator. `Spring.spring_form`
proves those operator properties for an unmasked periodic cube.
`FixedScaleScreen.periodic_load_is_native` identifies the exact
rectangular sheet stencil. `ExteriorScreen.exact_exterior_response`
places the live boundary trace and the three live exterior forces
in a retarded response on that sheet. `DarkExteriorDecay` supplies
a static pointwise estimate before illumination. None of these gives
a bound on the original detector by itself. A pointwise estimate
from the full-grid displacement norm would lose a power of the
refinement factor on this two-dimensional section.

Compress the native spring by the original exterior mask on both
sides, using its zero extension away from the exterior. Control the
depth-bond strain by the forced centered energy and sum the depth
increments from the cut to the unchanged detector footprint. The
path sum uses a distinct bond for each footprint column and depth.
The pass condition for this estimate is a coefficient independent
of the refinement factor when the native source is measured in
inverse-pitch-squared units. The full stage still requires the zero
or nonzero limits of the four live retarded sources. No new wall
boundary, fitted amplitude, or independent shot is used here.

`ExteriorStability.raw_drive_stability` proves that a uniform
bound on the native source times the refinement factor squared gives
a uniform bound on its original raw screen amplitude. The
implementation lifts the compressed real and imaginary recurrences
back to the exact complex native impulse. It proves that the
detector columns use distinct normal bonds and applies the exact
time and footprint weights. The stability coefficient is deliberately
coarse and independent of the refinement factor.
`native_bulk_screen_stability` applies the estimate to the same
live matter, restoring and direct reciprocal-area sources. Its
smallness hypotheses concern only the exterior portions, so the
material inside the wall is not required to have small density.

`DarkExteriorDecay.dark_well_vanishes_throughout_exterior`
extends the dark startup coefficient estimate from the screen row to
all exterior points, including near the periodic seam.
`DarkScreenLimit.native_dark_component_vanishes` applies it
through the receiver for the live transverse multiplier, under a
uniform amplitude bound for that multiplier over refinement.
`native_well_source_split` is an exact algebraic split on the
illuminated flight. One part is the initial axial well coefficient
times the live signal. The other is the change in the well
coefficient along the same flight times that signal. Under the
same amplitude bound, `native_restoring_limit_iff_illuminated`
identifies the continuum limit of the restoring channel with the
limit of the second part.

This closes the propagation estimate for small periodic drives and
the conditional removal of the dark startup coefficient at the
receiver. The remaining proof needs a uniform amplitude bound for
the nonlinear flight and limit estimates for the illuminated source
terms against the signed receiver. The crossing-bond input is a live
boundary trace and needs its own convergence argument. The four-way
live classification remains open.

### Bounding the live transverse field

Discovery starts at `88ac85f54f1487a1bf0a2f59de8dcdf4598ffc3b`
with C19Core `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
`LayeredWall.next_is_native` and `FixedScaleWall.flight_is_native`
fix the exact complex update and the one-packet launch.
`LayeredRotation.weighted_energy_drift` retains the moving reference
operator's work. `LayeredFlightBudget.replay_enclosure` requires
a checked reference and a finite native horizon. The Core
`region_centered_energy_balance` is for the gauge step and
`FlatClock.positionVariation` identifies the flat action variation.
Neither provides an unforced, conserved, coercive bound for this
illuminated discrete flight. The older `SlitRunaway` counterexample
uses a different preparation and time step.

The pointwise pass gate is a finite bound independent of refinement
through all native layers used by the original fixed measured screen.
Test the natural centered energy and its drift in the exact V3.7
step. Also retain the time sum of spatial norms in
`ExteriorStability.forced_depth_bound`. This allows a separate
receiver argument that asks for a mean-square or energy budget when
pointwise control is unavailable. Test against the same live fields,
wall and raw screen. A growing native-time bound, a finite grid peak,
or a conditional receiver bound does not pass the requested uniform
pointwise gate.

Use `FixedScaleWall.AxiallyBalanced` and
`FixedScaleScreen.periodic_load_is_native` to test the sign of the
scalar transverse stiffness about the dark equilibrium. The
reference calculation retains the native C19 bonds. Its purpose is
to distinguish a negative dark scalar stiffness from work generated
by the live density and coupled area channels.

#### Result

`DarkTransverseReference.dark_scalar_stiffness_nonnegative`
expresses the scalar transverse stiffness of the balanced dark
wall as a sum of positive weighted C19 bond squares. The axial
balance cancels the possibly negative local well contribution in
this form. The statement concerns the prepared axial profile.
The illuminated dynamics include time-dependent density and the
coupled area term.

`LiveChiEnergy.live_centered_energy_balance` gives the exact
one-update work defect for the position energy averaged over
adjacent layers plus their finite-difference kinetic energy.
`centered_energy_is_not_conserved` proves an increase even on a
homogeneous near-vacuum step. `homogeneous_escape` certifies
unbounded amplitude growth for a separate homogeneous large-data
trajectory of the same centered map. This rules out a blanket
amplitude estimate for all data from the restoring sign or from
conservation of that centered expression. It leaves the one-packet
flight question open.

`raw_drive_accumulated_l2` keeps the time sum of spatial norms all
the way to the original cut-71 raw detector. With a uniform bound
on centered energy averaged over the simulated sites and updates,
`dark_component_vanishes_of_live_energy_budget` removes the dark
startup part of the restoring channel there. The theorem retains
the actual live transverse multiplier. The needed budget permits
concentrated peaks and can also follow from a bound on the
accumulated work defect in `live_energy_budget_of_work`.
`restoring_limit_iff_illuminated_of_live_energy_budget` gives the
resulting exact criterion for the full restoring limit.

The same-history numerical amplitude audit keeps the live layered
wall, one launch and the original raw detector. Its samples use
double precision.

| Refinement | Global peak transverse χ | Exterior space-time RMS transverse χ | First-dark raw power relative to center |
|---|---:|---:|---:|
| 1 | 0.09015 | 0.00467 | 1.773% |
| 2 | 14.37982 | 0.02449 | 1.136% |

At refinement 2, the global peak occurs at base depth 62 on
update 13,807, inside cut 71. The exterior peak is 4.35356 at
base depth 71.5 on update 13,401. Both are later than the last
nonzero receiver weights over the tested offsets. The wall already
exceeds transverse amplitude 1 on update 9,562, so deleting only
late source times does not supply a small wall bound. Sampled
centered energy per site moved from 1496.8065 to 1496.8065
at refinement 1 and from 1498.4104 to 1498.0793 at refinement 2.
These are finite-grid diagnostics.

The uniform pointwise bound for the actual live family and its
uniform energy/work budget remain open. At this raw screen,
only the startup piece of the restoring contribution has the
conditional vanishing proof above. The crossing-bond drive is
dominant in the two numerical flights. Its limit and the limits
of the illuminated restoring, matter and reciprocal-area
drives remain open. The four original terms are still all
retained in the exact screen formula.

## Matched frozen-wall reference

This diagnostic uses the same both-open periodic three-layer geometry,
the same two upstream launch layers, and the same carrier clock and
footprint at 100/9 wavelengths. The live target follows the exact V3.7
complex centered map on C19Core
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The comparison pins the
axial material and axial χ while evaluating the full nonlinear native
transverse force, including area and spring. A material-only comparison
can keep the original axial matter phase rate and evolve all fields off
the original solid sites. The frozen histories are comparison probes.
Only the one-packet freely running wall defines the target detector.

Discovery at local `38c896e` identified
`ExteriorScreen.exact_exterior_response`, `driveRecord_add`,
`ScreenSourceLimits.raw_drive_as_measured_impulses` and
`LayeredMargins.margin_survives` for the transfer. The older
single-plane frozen benchmark in [the wall comparison](SLIT_FAR_FIELD.md#matched-comparison-of-the-three-wall-treatments)
uses other layers, screen normalization and a different preparation.
The public snapshot has related force-transfer and free packet
results without this prepared geometry. Fresh `before` scans
were blocked by registration gaps in the shared workspaces, so the
comparison uses those owner and Core pins and the cached indexes.

The comparison tests whether the raw frozen profile and the raw
live profile agree to within the frozen fringe's signed margin.
Compare complex tones without fitting amplitudes or phases. The
retarded difference is a proof tool. The raw live intensity is
taken from the original both-open run alone. No sealed or
single-slit shot, outgoing seed or fitted fringe enters it.
The strict end-to-end gate would require a rigorous reference
profile and uniform control of the live-to-reference defect
under refinement. Finite-resolution observations test this route.

### Matched raw readings

Each profile is read directly from its own both-open history. The
reference never normalizes or subtracts from the live raw reading.
The differences below use the original complex tones without phase
alignment. The largest defect is over offsets −40 through 40 and
uses the live center amplitude as its unit.

| Grid | Live first dark / center power | Frozen first dark / center power | Largest complex tone defect / live center amplitude |
|---|---:|---:|---:|
| 390 × 224 | 1.7730% | 1.7893% | 0.1047% |
| 780 × 448 | 1.1357% | 1.1678% | 0.4463% |

Offset 19 is the first minimum for both histories on both grids.
The frozen/live RMS deviations from the same finite-distance
Young comparison are 0.04107/0.04054 and 0.02221/0.02124,
respectively. The material-only control at refinement 1 also has
its first minimum at 19, with 1.7346% of its own center power.

The unsigned error budget based on the recorded complex differences
leaves all three fringe margins positive on both grids. In the
tightest comparison, offset 20 versus 19 on the doubled grid, it
leaves a lower margin of 0.0000944 times the live center power.
Keeping the actual signs of the complex corrections improves that
lower margin to 0.000981. The unsigned margin shrinks at refinement
2, and the largest tone defect grows. Two successful finite tests
cannot supply a uniform bound or a vanishing defect.

At refinement 1, propagation of the four drives reconstructs
each raw record within 1.18e-15. At offset 19 the live-to-frozen
differences in the crossing and restoring channels are 0.07415%
and 0.04023% of the live center amplitude. Each of the matter
and direct area differences is below 3e-11 of that amplitude
there. The total defect is 0.09416%; these drives combine as
complex amplitudes. This is a signed diagnostic of the existing
four channels at cut 71.

`FrozenWallReference.raw_screen_eq_frozen_add_defect` proves that
the exact live screen is the frozen raw screen plus the retarded
response of the difference in exterior sources.
`frozen_sources_exterior` shows the frozen reference has only the
crossing-bond and restoring channels at cut 71. The live material
and reciprocal-area channels still enter the defect.
`live_margin_of_frozen_budget` specifies the signed bound that
transfers any certified frozen margin to the *raw live* screen.
`live_power_limit_of_frozen` transfers a frozen continuum tone
limit when the received defect vanishes. The reference continuum
limit and the uniform live-to-reference estimate remain open.

```text
python -B -X utf8 experiments/layered_fixed_scale_probe.py --scale 1 --wall live --record-carrier
python -B -X utf8 experiments/layered_fixed_scale_probe.py --scale 1 --wall frozen-axial --record-carrier
python -B -X utf8 experiments/layered_fixed_scale_probe.py --scale 1 --wall frozen-solid --record-carrier
python -B -X utf8 experiments/compare_layered_wall_reference.py <live-jsonl> <reference-jsonl>
```

Repeat the live and held-axial commands with `--scale 2` for the
doubled grid. The comparison script checks that both receipts used
the same preparation and detector offsets. The held-axial engine
checks its complex transverse update against the original V3.7 step.
For the channel reconstruction use
`python -B -X utf8 experiments/layered_fixed_scale_sources.py --scale 1`
with and without `--frozen-axial`.

## Refinement of the matched reference

Proof discovery starts at `87b552fa55104e0588633ce45f3b29577a1da26b`
with Core `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The owner
providers are `frozen_signal_step`, `frozen_sources_exterior`,
`raw_screen_eq_frozen_add_defect`, the original
`raw_aperture_bound`, `DarkScreenLimit.dark_uniform_envelope`,
the fifth-power gap `ScreenDensityLimit.well_positive_gap`,
and `ExteriorStability.raw_drive_accumulated_l2`.
The aperture theorem requires control of the transmitted slit traces
and background transmission. The frozen projection removes exterior
matter and direct area locally but retains the full illuminated
well. Core's regular reference estimates require Taylor control and
bounded native elapsed time. Neither assumption is an established
property of this fixed carrier scale, where native flight time grows
with the refinement index. Fresh preflight in both workspaces hit
registry coverage gaps in other checkouts. The exact owner sources,
Core pin and available cached discovery supplied the proof handoffs.

The pass gate requires a nonzero Young profile and a sufficient
defect estimate on the original detector at fixed measured scale,
with the original one-packet input and exact live evolution. First
test whether the exact frozen projected well is compatible with a
regular nonzero continuum wave on the detector. If the regular
limit fails, use the actual retarded source test to look for a weak
receiver limit. A fitted slit output, a weakened input amplitude, or
a change to the well or receiver does not meet this gate.

### Where smooth refinement stops

The frozen exterior has zero local matter, and the original dark
axial restoring coefficient tends uniformly to zero at the screen.
The incident wave still adds its own squared amplitude to the χ
density. The exact fifth-power well gives a lower bound proportional
to the eleventh power of the transverse amplitude for the added
restoring force. That coefficient does not carry a power of the
refined pitch. At fixed native time step it remains in the same
bulk equation that sets the frozen detector samples.

`FrozenWallLimit.regular_frozen_screen_tends_to_zero` proves that
if the native centered-time and C19 spatial second differences
vanish uniformly at the original detector, the frozen raw
carrier tends to zero. The condition includes ordinary uniform
smooth-field convergence on the shrinking detector stencils.
It obstructs a nonzero smooth frozen-wave proof. It leaves a
weak limit with unresolved nonlinear oscillations open.

`RefinementDefect.raw_difference_le_accumulated_defect` gives an
explicit grid-independent upper gain for the exact live-to-frozen
source norm on the original retarded exterior. The source includes
the two crossing traces, both illuminated wells and the live
matter and area forces. Its integrated spatial norm is a sufficient
condition for the raw difference to vanish. Uniform gain alone
supplies no bound on how small that particular source norm is.
`raw_difference_as_tested_primitive` instead moves one time
difference onto the original detector weights. It keeps the signed
integrated forces and the terminal weight, so cancellation can be
used in a future quantitative estimate without requiring a
pointwise-small wall field.

### Third matched resolution

The `--scale 3` run uses 1,170 × 672 sites and 21,045 native
updates. The same detector samples at 100/9 wavelengths. Both raw
histories keep their first dark offset at 19.

| Grid | Live first dark / center power | Frozen first dark / center power | Largest complex tone defect / live center amplitude |
|---|---:|---:|---:|
| 390 × 224 | 1.7730% | 1.7893% | 0.1047% |
| 780 × 448 | 1.1357% | 1.1678% | 0.4463% |
| 1,170 × 672 | 1.2374% | 1.2769% | 2.5624% |

On the third grid the unsigned comparison fails for the offset
20 versus 19 margin. Its lower bound is −0.001312 of center power.
Keeping the sign yields +0.000675 and the directly read live
margin is +0.000775, in the same units. These are binary64
observations and do not certify the limiting margin. The raw
fringes survive all three tested grids, with a growing maximum
complex defect. A vanishing received defect and a nonzero frozen
Young profile in the full weak refinement remain open.

## Live axial density compensation

Discovery at owner `1b1356d1c54dde4bdce7ae1c01b3c5266be197f6`,
Core `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`, started with
`native_well_source_split`, `first_axial_kick`, `well_positive_gap`,
`raw_drive_as_measured_impulses`, and the existing live-to-frozen
primitive identity. The first two split the dark coefficient and
set the initial axial motion. They leave open whether the changing
axial density cancels the density added by the single traveling wave
and how that signed change propagates to the detector. Cached public
results concern other preparations or local probes. Both shared
preflight commands encountered the existing registry coverage gaps;
the local owner declarations and the pinned Core were checked directly.

The test uses the unchanged three-layer exact V3.7 live orbit and
the original raw receiver at 100/9 wavelengths. At each native site
and step, separate the resting coefficient, the contribution of the
actual transverse wave with the initial axial density as baseline,
and the axial density change of that same live state. Propagate
each signed term through the original retarded exterior. Also
measure the density balance at the actual detector sites. The
comparison between forces is algebra within one history; the raw
record comes directly from the live history. Exact cancellation
requires preservation of the initial total χ density wherever
the transverse wave is nonzero. An apparent cancellation at the
receiver alone would not establish that local preservation. A
finite-resolution measurement cannot establish a weak continuum
limit or a translated pair of slit outputs.

### Local density and signed restoring tone

Let the initial axial density at a site be the dark density.
The transverse term measures the native well change from adding
the **actual** wave density to that baseline. The axial term
measures the further native well change when the **actual** axial
density is used. Multiplying both by the live wave and adding
the initial well term produces the full V3.7 restoring force.
`raw_screen_from_compensation` propagates the resulting terms
through the exact cut-71 exterior to the original raw detector.

`compensation_iff_density_restored` and
`uncompensated_density_controls_local_force` use strict monotonicity
and the exact fifth-power gap. The first native kick lowers axial
χ at the incident center. `first_update_retains_density_excess`
proves that at least 0.001 of excess squared χ density remains
there after that kick, for every refinement and every permitted
balanced dark profile. This is a statement about the launch.

There is also an exact limit to what axial depletion can cancel.
`local_force_floor_above_axial_capacity` proves that when the
wave's squared transverse amplitude exceeds the initial axial
density, a positive excess persists even if the axial component
falls to zero. In the earlier doubly refined live amplitude audit,
the axial drop first offsets about 95% of the transverse rise at
depth 60 during wall interaction. At update 11,932 and depth 65,
the added transverse density is 100.70, above the starting axial
density of 55.36. The observed relief there is 52.92, close to the
available maximum, and 47.78 of excess remains. These are local
samples inside the wall. The raw detector attribution below is
computed in the exterior beginning at cut 71.

The numerical local density test uses the same detector footprint
and time window with nonnegative weights. It reports the weighted
RMS of the total density excess divided by the weighted RMS of
the excess from the wave alone. A value of zero would give full
local compensation, and a value of one is the fixed-axial baseline.
At offset 19 the RMS ratios are 7.30, 30.40 and 34.62. The
weighted axial/wave density correlation switches from opposing
to reinforcing and back to opposing at that offset. An opposing
correlation alone does not guarantee a small time-dependent
excess. These ratios use the small local transverse density as
their denominator near the dark band.

The signed forces reach the detector in complex quadrature.
The following values are for offset 19. The illuminated increment
is the signed sum of the transverse-only and live axial terms.
An illuminated/transverse ratio of zero would indicate cancellation
at the receiver.

| Refinement | Illuminated / transverse-only amplitude | Illuminated / raw carrier amplitude | Dark startup / raw carrier amplitude |
|---|---:|---:|---:|
| 1 | 0.780 | 0.000182% | 12.90% |
| 2 | 1.015 | 0.000182% | 4.15% |
| 3 | 1.083 | 0.000181% | 3.87% |

The axial motion partly suppresses the received increment on the
first grid and increases it on the finer two. The illuminated
increment is tiny on all three grids even without systematic axial
cancellation. The dark startup term dominates the restoring
attribution on these grids. These are coherent contributions,
so their magnitudes do not add. The three propagated complex
terms reconstruct the directly propagated restoring tone within
4.4e-17. The raw readings agree with the earlier independent
matched flights within 7e-18 at all five tested offsets.
This does not provide a uniform or vanishing bound on the received
illuminated increment.

```text
python -B -X utf8 experiments/layered_chi_compensation.py --scale 1
python -B -X utf8 experiments/layered_chi_compensation.py --scale 2
python -B -X utf8 experiments/layered_chi_compensation.py --scale 3
```

## Signed illumination budget for the raw dark fringe

The proof starts at owner `f657a51`, Core
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The relevant owner
declarations are `raw_screen_from_compensation`,
`LayeredMargins.margin_error_exact`,
`RefinementDefect.drive_as_tested_primitive` and
`ExteriorStability.screen_line_l2_bound`. They supply the same
exact history, the signed power expansion, the terminal-aware
temporal test and the finite cut-71 propagation estimate.
Their existing statements do not bound the signed contribution
of the actual nonlinear force uniformly through refinement.
The two fresh discovery commands hit the existing shared registry
coverage gaps. The recorded owner declarations, Core pin, and
cached searches provide the checked handoffs.

The strict gate requires bounding the adverse contribution at
offsets 0, 18, 19 and 20 below the corresponding same-history
power reserves as the lattice is refined. The measured distance,
one incoming wave, live V3.7 evolution, raw detector and carrier
phase remain those of the original flight. Source components in
the proof are additive contributions from that one history. No
second shot, frozen wall, prescribed outgoing amplitude or fitted
phase can supply a pass. A finite numerical margin is a diagnostic.

The planned estimate transfers one time difference to the actual
detector weight. Test whether this makes accumulation of the
signed nonlinear force small enough. Retain the exact sign in the
bright/dark comparison and keep the dark quadratic cost.

### Signed transfer and cutoff test

`raw_margin_illumination_identity` uses the original raw amplitude
and expands its power. The comparison reserve is contributed by the
other drives on that same live history. The exact correction has a
joint signed linear term, a favorable bright squared term and an
adverse dark squared term. `illumination_tone_as_signed_sum` expresses
the correction against differences of consecutive receiver weights.
The two dark quadratures have their own signed tests.
`raw_dark_fringe_eventually_of_time_budgets` proves all three raw
fringe inequalities if bounds on the adverse time contributions and
dark quadratures fit inside their reserves eventually. The three
comparisons are offset 19 versus one fiftieth of the central power
and versus the two adjacent offsets 18 and 20.

`ReceiverTimeBound.receiver_difference_bound` proves that an interior
detector weight difference is at most `h/(10*s^3)` on the actual
clock and taper. `raw_drive_primitive_gain_before` turns this into
a gain proportional to `1/s` on accumulated spatial norms of the
signed force prefixes, including the final receiver weight. The
exact detector taper can exclude later source times without changing
the raw detector record.

On the doubled grid, the numerical full-window spatial-prefix bound
for illumination at offset 19 is 2.79e6 in native tone units. Cutting
at the last possible active detector step reduces it to 1.28e4. The
allowable dark-tone magnitude there for the tightest margin is
1.96e-3 even when using the measured signed linear term. The spatial
norm bound loses the cancellations needed to close the comparison,
even inside the receiver window. That is a failure of this estimate.

Using the signed detector sums, the largest observed adverse
illumination cost, divided by the corresponding reserve among the
three comparisons, is 0.000415% on the original grid, 0.001760% on
the doubled grid, and 0.002107% on the tripled grid. These numbers use
one originally launched wave and the full native fields. The cost
uses the signed response and the dark squared term. It gives no
credit for the favorable bright squared term.

The stricter time-by-time test discards favorable linear steps only
after the bright and dark responses are combined at each step. It
also bounds each dark quadrature by its absolute sum over time.
Its maximum cost relative to the matching reserve is 0.006996% on
the original grid and 0.008492% on the doubled grid. Both pass all
three comparisons numerically. The primitive and direct retarded
representations agree within 3.7e-22 in tone units, and the raw
readings match the original receipts exactly at the tested offsets.

```text
python -B -X utf8 experiments/layered_chi_compensation.py --scale 1 --primitive-budget
python -B -X utf8 experiments/layered_chi_compensation.py --scale 2 --primitive-budget
```

The remaining implication is a uniform estimate of the projected
source contributions and a corresponding live reserve over refinement.
Binary64 margin checks supply evidence at finite grids. Neither a
uniform signed bound on the actual force nor fringe preservation
through arbitrary refinement is established by these measurements.

## Direct receiver test at each source cube

The target is positivity of all three native raw margins eventually
at fixed carrier-relative distance. The pass requires actual bounds
along the same refining family and a positive reserve for each
comparison. The proof uses the same live wall, original one-packet
startup, native action, periodic sheet and screen clock. No frozen
wall, blocked-wall subtraction, fitted phase or additional launch can
supply a pass.

At owner revision `1d0450badc724d60104771925e7c618ab32e216d`,
`ExteriorScreen.causalSum` supplies the native exterior propagator,
`IlluminatedFringeBudget.tile_illumination_is_native` supplies the
actual periodic force, and `raw_margin_from_signed_tests` supplies
the original margin gate. `ReceiverAdjoint.receiver_error_identity`
is for a nonlinear approximation error with a real inner product.
Here the target is the complex screen functional applied to actual
forces and the matching bilinear adjoint. The previous whole-exterior
primitive bound loses the phase and position of the contributing
forces. The missing implication is a bound on the retarded response
at those force cubes that stays smaller than the live reserves under
refinement. The exact Core pin is
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The local owner source
and cached public discovery results cover the declarations above.

For the exact preparation, `FixedScaleWall.exists_equilibrium` supplies
one periodic positive axial profile at each scale. The maximum argument
in `LayeredWall.axial_comparison` applies to the original sheet, so the
comparison can be reused at every scale once the finite representatives
are parameters. Uniqueness here concerns the prepared dark axial
profile in the proven interval, before the incoming packet is added.
The existing `Causality.causal_box` at the same pin gives a finite
past box for the full three-dimensional history. The receiver's
projected two-dimensional linear propagator acts on periodic force
columns, so its own support bound must cover all copies of a force
cube and the exact force-to-sample time index.

### Source pairing and margin test

`drive_source_pairing` expands the exact raw detector as a retarded
force-cube kernel times the actual force. `drive_backward_pairing`
computes the same functional using a backward sweep, including the
last receiver reading. The kernels depend only on the centered
exterior propagator and the existing clock, footprint and taper.
`contribution_from_density` makes the relevant phase visible at the
force cube. The complex product of the detector kernel and live
transverse wave is multiplied by the signed density imbalance and
the real V3.7 well polynomial.

`receiver_band_bounds` adds the bright and dark linear tests before
charging the adverse part in each time and depth band. It independently
bounds the two dark quadratures by absolute sums across bands.
`raw_margin_lower_from_source_bands` gives a lower bound on the
original power margin with the favorable bright square discarded.
`raw_fringe_eventually_of_source_bands` applies the bound to all three
comparisons on any refining family satisfying its stated relative
floor and nonzero-center hypotheses.

The diagnostic accumulates the native interface, matter, dark-well
and reciprocal-area terms directly from the same run. It pairs the
remaining illuminated restoring force with a backward detector for
each offset. The comparison checks reconstruction against the actual
live screen and checks the replayed terminal receiver state. It uses
16 original grid cells per depth band, or `16*s` sites on each
refined grid. No second wall history
enters either sum.

```text
python -B -X utf8 experiments/layered_receiver_pairing.py --scale 1
python -B -X utf8 experiments/layered_receiver_pairing.py --scale 2
python -B -X utf8 experiments/layered_receiver_pairing.py --scale 3
```

The margins below are lower bounds from the depth-band rule evaluated
in binary64, divided by the raw center power. A value of 0.001 is
0.1% of the center power. The last column is the largest fraction
of any matching reserve used by the restoring-force budget.

| Grid | Center/50 vs. 19 | 18 vs. 19 | 20 vs. 19 | Largest reserve cost |
| --- | ---: | ---: | ---: | ---: |
| 390 × 224 | 0.002270077 | 0.007709494 | 0.002216920 | 0.0007524% |
| 780 × 448 | 0.008643362 | 0.009139771 | 0.000985450 | 0.0018011% |
| 1,170 × 672 | 0.007625860 | 0.009249253 | 0.000774549 | 0.0021546% |

On the original grid, charging each depth row separately
(`--band-width 1`) still passes every comparison. Its worst
restoring-force cost is 0.0013477% of the matching reserve.
On the tripled grid the source sums reconstruct all four raw complex
readings to within `2.0e-15`. The tightest comparison is with offset 20.
Its measured lower margin after the restoring-force budget is
`0.000774549` of the center power. The retained margin decreases
across these three grids, so its eventual lower floor cannot be
inferred from the small restoring-force cost.

### Red-team boundary

The numerical test splits a single live history by additive native
forces. The direct screen remains the sum of those forces, including
the bright quadratic term and any leakage. The scale factor leaves the
distance from the last layer at 100/9 incident wavelengths. The code
uses the incident carrier as clock and ruler in that chart. It never
constructs an outgoing wave or a comparison wall.

The original spatial-prefix estimate failed because it charged sources
with their magnitude even when their location and phase give them
little weight at this detector. Pairing the source with the actual
retarded screen gives a much smaller diagnostic penalty on the same
shots. The exact finite-box test also rules out some source events
before bounding their magnitude. That box grows by a whole lattice
site per update and does not by itself give a uniform amplitude
bound at a fixed measured distance.

The positive margins on finite grids are numerical values. The
rigorous refinement gate remains open. No current estimate gives a
uniform upper bound on the matched live source sums together with a
positive lower bound on the reserve supplied by the other live
drives. In particular, even a vanishing illuminated restoring
contribution would need a separate bound on the native slit-output
and leakage combination before it could certify the three margins.
