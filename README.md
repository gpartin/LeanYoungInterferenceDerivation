# Lean Young Interference Derivation

This Lean project derives Young's bright and dark angular fringe laws in a
directional Fourier receiver on the exact centered C19 V3.7 evolution, in the
weak-launch limit. Two equal prepared optical profiles are translated copies.
The preparation combines them before evolution, and the receiver reads the
transverse component of the resulting single χ history.

For spacing $d$, wavelength $\lambda$, and direction $\theta$, the weak
two-source intensity in a selected channel, relative to its single-source
intensity $I_1$, is

$$
I_+ = 4 I_1 \cos^2\!\left(\pi d\sin\theta / \lambda\right).
$$

The bright orders have $d\sin\theta=m\lambda$, and the dark orders have
$d\sin\theta=(m+\tfrac12)\lambda$, for accessible integer orders $m$.
Changing the sign of the second source gives the complementary sine-squared
law. These formulas compare the two-source and single-source intensities
in the same channel, so they allow a direction-dependent source envelope.

## Directional receiver

1. [Native](LeanYoungInterferenceDerivation/Native.lean) embeds a real,
   three-dimensional periodic preparation in the complex two-field action,
   proves it runs the exact synchronous step, and differentiates the resulting
   history at zero launch amplitude for every fixed layer. The spring remains
   and the flat well has zero first derivative on the prepared reference.
2. [Receiver](LeanYoungInterferenceDerivation/Receiver.lean) proves the
   translation rule by reindexing the detector sum and derives the normalized
   bright, dark and phase-reversed intensities.
3. [Experiment](LeanYoungInterferenceDerivation/Experiment.lean) constructs the
   receiver from the three-dimensional periodic Fourier characters and proves
   weak-launch limits for the exact history. The relative source phase comes
   from the physical displacement expressed in lattice coordinates.
4. [Geometry](LeanYoungInterferenceDerivation/Geometry.lean) converts the
   phase to the projected baseline in wavelength units. For a physical
   direction interpretation, use the resolved wavevector representative
   within the lattice's first Brillouin zone.
5. [Propagation](LeanYoungInterferenceDerivation/Propagation.lean) gives the
   directional coefficient's actual C19 time recurrence and a nonzero
   point-source control after one update.

The exact preparation uses a norm-19 homogeneous χ reference and an invariant
zero-Ψ slice, with the transverse disturbance supplying the launched signal.
No component of χ is frozen. The intensity is the squared modulus of the
reference-subtracted directional amplitude divided by launch strength squared.
The common pitch in the geometry cancels from the angle law.

## Local screen

- [Exact nonlinear controls](LeanYoungInterferenceDerivation/ScreenWitness.lean)
  follow two separated launches to a quiet site. At the first arrival,
  equal signs double the single-source amplitude and opposite signs cancel.
  [The detector estimate](LeanYoungInterferenceDerivation/LocalDetector.lean)
  also bounds the normalized amplitude error by a tenth-power launch term
  on any fixed finite history.
- [Outgoing pulse and screen](LeanYoungInterferenceDerivation/OutgoingScreen.lean)
  sample two explicitly prepared three-dimensional pulses into the native
  initial layers. They derive the finite-screen tone from actual travel times.
  The centered energy estimate controls the local detector error as the mesh
  is refined at fixed screen distance. Taking the far-screen limit then yields
  the complementary cosine-squared and sine-squared laws.
- [Screen spacing](LeanYoungInterferenceDerivation/ScreenGeometry.lean)
  gives the small-angle plane spacing $\lambda L/d$ for nonzero port separation
  and fixed fringe order.

These results concern a prepared transverse sector, a local time-windowed
readout, and a common coordinate unit for each refinement. The proof takes
the launch strength to zero first, refines the same physical geometry second,
and takes the far-screen limit third. This result concerns outgoing pulses.
The live material-slit work has its own hypotheses and open limit below.
See the [red-team review](SCREEN_REVIEW.md).

## Research paper

Greg D. Partin (2026), *Local Young Interference from a Two-Field C19 Lattice Action: Exact finite-lattice controls and an ordered weak-launch, fixed-screen and far-screen limit*, version 1.0. [Published DOI](https://doi.org/10.5281/zenodo.25701455) · [Concept DOI](https://doi.org/10.5281/zenodo.25701454) · [PDF](paper/YoungInterference-v1.pdf) · [LaTeX](paper/YoungInterference-v1.tex) · [Research paper information](paper/README.md).

The local-screen proof was accepted in [LeanPool PR #1700](https://github.com/LeanPool/lean-pool/pull/1700) and integrated into the [exact verified owner revision](https://github.com/gpartin/LeanYoungInterferenceDerivation/tree/c41089206a80e976072b93596f40a4834781598d). The paper covers the outgoing-pulse result. The manuscript is CC BY-NC-ND 4.0, separate from the MIT Lean source.

## Live slit encounter

[The exact finite slit test](LeanYoungInterferenceDerivation/LiveSlits.lean)
starts with a single upstream wavefront and two openings in a prepared
material plane. Both fields evolve by V3.7. The transverse signal behind
each opening exceeds its separately sealed control and the reading between
the openings. Lean checks this at two successive downstream depths and
proves that the wall alone cannot generate the measured transverse signal
from its axial preparation. The [slit report](SLIT_RESEARCH.md) gives the
scope of the proof, the numerical controls, and the remaining screen bridge.

[The angular slit proof](LeanYoungInterferenceDerivation/SlitDirectional.lean)
derives Young's cosine-squared factor from the same exact live history during
the window before the aperture cones overlap. A
[local screen bound](LeanYoungInterferenceDerivation/SlitScreenTransfer.lean)
identifies the propagation errors that still need to decay with screen
distance. [The far-field report](SLIT_FAR_FIELD.md) records the instability
of the original preparation and the time-step and wall-preparation tests.
[The screen gate](LeanYoungInterferenceDerivation/SlitScreenGate.lean)
certifies wall escape in the original history and gives an exact moving-window
readout of its leading signal. The window misses the expected slower
long-wave arrival at large depths. The live-aperture far-screen convergence
gate remains open.

[The retarded source split](LeanYoungInterferenceDerivation/SlitRetardedSource.lean)
separates the actual matched reading into the propagated early and late drives.
The early contribution keeps the exact Young angular factor at every depth
and layer. Its local screen profile approaches the fringe prediction in the
finite diagnostic. The raw screen reading includes the late drive too.

[The late force attribution](LeanYoungInterferenceDerivation/SlitLateForces.lean)
keeps the restoring, matter and reciprocal area responses separate in the
actual detector record. [The escape proof](LeanYoungInterferenceDerivation/SlitRunaway.lean)
rules out a uniform density cap for the original discrete history.
The direct slow-arrival detector has yet to resolve Young fringes.

The [fixed-scale layered wall](FIXED_SCALE_YOUNG.md) is a separate live
preparation with one incoming wave. Lean derives its exact unsubtracted
screen response and phase-sensitive bounds on three dark-fringe margins.
All three numerical margins are positive on the three tested grids.
Uniform positivity and the live continuum fringe profile remain open.

## Verify

Run `python verify.py` with the pinned Lean toolchain in a standalone
checkout, or `python -X utf8 c19.py verify LeanYoungInterferenceDerivation`
from a registered C19Workspace checkout. The project uses C19Core
[c4cc12f](https://github.com/gpartin/C19Core/tree/c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7).
The checker builds the complete proof and audits the main declarations.

The reference textbook form is
[OpenStax, Young's Double-Slit Experiment](https://openstax.org/books/college-physics/pages/27-3-youngs-double-slit-experiment).
See [the proof design](DESIGN.md) for provider selection and claim gates.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)

## Independent outgoing Helmholtz kernel comparison

The new additive comparison identifies each actual native spherical-trace
tone with four pi times TauCeti's independent three-dimensional outgoing
Helmholtz kernel at the real detector-to-source displacement, multiplied
by the original pulse tone. The two-source amplitude and normalized
local trace power agree exactly, and the existing native measured
screen refinement theorem has that same independently expressed limit.
This uses the original prepared pulse, geometry, positive frequency
and readout; it is not a proof of arbitrary three-dimensional scattering,
point-source distributional identities or empirical wave behavior.
The independent provider is TauCeti (Apache-2.0), pin
[8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8).
