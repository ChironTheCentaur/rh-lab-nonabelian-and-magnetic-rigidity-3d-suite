# Curved 2D and 3D Non-Abelian and Magnetic Scattering / X-Ray Rigidity Suite (Lean 4.36.0)

Standalone, axiom-clean, **359-module** Lean 4.36.0 + Mathlib formalization suite consolidating **4 verified geometric inverse-problems developments** (**19 comparator theorems**, including explicit non-vacuity and non-trivial witness theorems):

1. **Curved 2D/3D Non-Abelian Scattering Rigidity (K < 0 & K_g > 0, O(m) Preservation & so(3) Witness — PSU 2012, PSUZ 2019)** (`NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian`):
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian.naScattering_posCurv_2d_zero_hyp`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian.naScattering_posCurv_3d_cube_zero_hyp`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian.naScattering_curved_3d_cube_zero_hyp`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian.naScattering_orthogonal_preservation_3d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.CurvedNonAbelian.concrete_posCurv_nonabelian_so3_witness_3d`

2. **Positive-Curvature Magnetic X-Ray & Boundary-Action Deformation Rigidity in 2D/3D (K_mag > 0, kappa * T^2 < 1 — DPSU 2007)** (`NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction`):
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction.magnetic_xray_injective_positive_curv_2d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction.mag_boundary_action_deformation_rigidity_positive_curv_2d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction.magnetic_xray_injective_positive_curv_3d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction.mag_boundary_action_deformation_rigidity_positive_curv_3d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticLensAction.concrete_positive_magnetic_curvature_witness`

3. **Non-Abelian X-Ray Transform: Curved Matrix Pestov (2D/3D), Global Real-Analytic Gauge Equivalence (d >= 2) & SU(2) Witness (Novikov 2002, PSU 2012, PSUZ 2019)** (`NonAbelianAndMagneticRigidity3DSuiteChallenge.NonAbelianXRay`):
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.NonAbelianXRay.nonabelian_smooth_curved_2d_gauge_equiv`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.NonAbelianXRay.nonabelian_smooth_3d_cube_gauge_equiv`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.NonAbelianXRay.nonabelian_global_analytic_gauge_equiv_nd`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.NonAbelianXRay.nonabelian_su2_unitary_scattering_witness`

4. **Curved 2D/3D Magnetic Geodesic Flow, Boundary-Action Gauge Invariance & Magnetic Pestov X-Ray Rigidity (DPSU 2007)** (`NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay`):
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay.magnetic_lorentz_flow_and_action_gauge_invariance`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay.magnetic_xray_stability_2d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay.magnetic_xray_solenoidal_injective_2d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay.magnetic_xray_solenoidal_injective_3d`
   - `NonAbelianAndMagneticRigidity3DSuiteChallenge.MagneticXRay.magnetic_cyclotron_and_neg_curvature_witnesses`

## Scope & Fidelity Notes

None between Palomar.Challenge and Palomar.Solution. Scope notes relative to the cited literature: (1) Quantitative positive-curvature non-Abelian and magnetic rigidity theorems replace abstract simplicity / assumed transport solutions with explicit smallness bounds T^2 * (M_eff^2 + kappa) < 1 and kappa * T^2 < 1 on isothermal squares [-L/2, L/2]^2 and cubes [-L/2, L/2]^3 (3D cube results proceed via 2D planar slice gluing); (2) Smooth Pestov theorems in NonAbelianXRay and MagneticXRay take explicit C^3 Pestov-admissible transport solutions under K <= 0 / K_mag <= kappa without restricting non-Abelian matrices to skew-Hermitian/unitary algebras, while global real-analytic non-Abelian gauge equivalence holds in any dimension d >= 2; (3) Magnetic Hamiltonian flows and boundary action functionals are formalized directly in Euclidean coordinates via Mathlib ODE derivatives (HasDerivAt). This suite is a formalization and quantitative adaptation of published geometric inverse-problems results, not a claim of new mathematics.

> Zero `sorry` (outside deliberate `Palomar/Challenge.lean` placeholders), zero `native_decide`, strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
