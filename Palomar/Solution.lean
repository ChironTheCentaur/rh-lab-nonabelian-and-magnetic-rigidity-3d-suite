/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D
import MathlibExt.Analysis.Scattering.MagneticLensRigidity3D
import MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D
import MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D
import MathlibExt.Analysis.Scattering.NonAbelianXRay3D
import MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace NonAbelianAndMagneticRigidity3DSuiteChallenge

/-! ### Curved 2D/3D Non-Abelian Scattering Rigidity (K < 0 & K_g > 0, O(m) Preservation & so(3) Witness — PSU 2012, PSUZ 2019) -/

namespace CurvedNonAbelian
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace NNReal

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
def frobSq {m : ℕ} (M : MatR m) : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2

noncomputable def hypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  ε * Real.log (1 + (q 0) ^ 2 + (q 1) ^ 2)

noncomputable def posBumpConfFactor (q : R2) : ℝ :=
  (1 / 1000 : ℝ) * Real.log (1 + (q 0 ^ 2 + q 1 ^ 2)) +
    (1 / 50000 : ℝ) / (1 + 100 * (q 0 ^ 2 + q 1 ^ 2)) ^ 2

noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

noncomputable def matConnEval2D {m : ℕ} (μ : R2 → ℝ) (A₀ A₁ Φ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)) + Φ (xy2 p)

noncomputable def naSmoothMeffSq (M_μ M_A M_Φ : ℝ) : ℝ :=
  8 * ((2 * Real.pi) ^ 2 + 2) * M_μ ^ 2 * M_A ^ 2 + 16 * M_Φ ^ 2

noncomputable def geodesicVecField (μ : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))

noncomputable def odeFlowEps (W : R3 → R3) (t : ℝ) (p : R3) : R3 :=
  Classical.epsilon (fun γ : ℝ → R3 => γ 0 = p ∧ ∀ s, HasDerivAt γ (W (γ s)) s) t

def IsBoundedContDiff (n : ℕ) (W : R3 → R3) : Prop :=
  ContDiff ℝ n W ∧ ∀ k ≤ n, ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ k W x‖ ≤ C

def IsGeodesicallyConvexSquareEps (a : ℝ) (μ : R2 → ℝ) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (odeFlowEps (geodesicVecField μ) t₁ p) 0| < a →
    |xy2 (odeFlowEps (geodesicVecField μ) t₁ p) 1| < a →
    |xy2 (odeFlowEps (geodesicVecField μ) t₂ p) 0| < a →
    |xy2 (odeFlowEps (geodesicVecField μ) t₂ p) 1| < a →
    |xy2 (odeFlowEps (geodesicVecField μ) t p) 0| < a ∧
      |xy2 (odeFlowEps (geodesicVecField μ) t p) 1| < a

def HasUniformEscapeTimeEps (L T : ℝ) (μ : R2 → ℝ) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (odeFlowEps (geodesicVecField μ) t p) 0| < L / 2 ∧
      |xy2 (odeFlowEps (geodesicVecField μ) t p) 1| < L / 2)

def HasEqualNAScatteringDataEps {m : ℕ} (L T : ℝ) (μ : R2 → ℝ)
    (A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m) : Prop :=
  ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
    ∀ Y : ℝ → MatR m,
      (∀ i j, Continuous (fun t => Y t i j)) →
      (∀ t i j, HasDerivAt (fun s => Y s i j)
        ((-(matConnEval2D μ A₁₀ A₁₁ Φ₁ (odeFlowEps (geodesicVecField μ) t p)) * Y t +
          Y t * matConnEval2D μ A₂₀ A₂₁ Φ₂ (odeFlowEps (geodesicVecField μ) t p)) i j) t) →
      Y (-T) = 1 → Y T = 1

section Bridge

private lemma geoFlowEps_eq {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (t : ℝ) (p : R3) :
    odeFlowEps (geodesicVecField μ) t p =
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK t p := by
  have hex : ∃ γ : ℝ → R3, γ 0 = p ∧ ∀ s, HasDerivAt γ (geodesicVecField μ (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK s p,
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_zero hM hK p,
      fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_hasDerivAt hM hK p s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique hM hK hspec.1 hspec.2 t

private lemma toExtGeoConvex {a : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (h : IsGeodesicallyConvexSquareEps a μ) :
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsGeodesicallyConvexSquare a hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [geoFlowEps_eq hM hK t₁ p]) (by rwa [geoFlowEps_eq hM hK t₁ p])
    (by rwa [geoFlowEps_eq hM hK t₂ p]) (by rwa [geoFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [← geoFlowEps_eq hM hK t p]; exact hres.1,
    by rw [← geoFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma fromExtGeoConvex {a : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (h : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsGeodesicallyConvexSquare a hM hK) :
    IsGeodesicallyConvexSquareEps a μ := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [← geoFlowEps_eq hM hK t₁ p]) (by rwa [← geoFlowEps_eq hM hK t₁ p])
    (by rwa [← geoFlowEps_eq hM hK t₂ p]) (by rwa [← geoFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [geoFlowEps_eq hM hK t p]; exact hres.1,
    by rw [geoFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma toExtEscape {L T : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (h : HasUniformEscapeTimeEps L T μ) :
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.HasUniformEscapeTime L T hM hK := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [geoFlowEps_eq hM hK t p] at hres

private lemma fromExtEscape {L T : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (h : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.HasUniformEscapeTime L T hM hK) :
    HasUniformEscapeTimeEps L T μ := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [← geoFlowEps_eq hM hK t p] at hres

private lemma toExtScat {m : ℕ} {L T : ℝ} {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (h : HasEqualNAScatteringDataEps L T μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    MathlibExt.Analysis.Scattering.NonAbelianFlowXRayPassage3D.HasEqualNAScatteringData
      L T hM hK A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ := by
  intro p hp0 hp1 Y hYc hYd hYm
  exact h p hp0 hp1 Y hYc (fun t i j => by
    have hfl := geoFlowEps_eq hM hK t p
    have hd := hYd t i j
    rw [← hfl] at hd
    exact hd) hYm

end Bridge

theorem naScattering_posCurv_2d_zero_hyp {m : ℕ} {L T M_μ M_A M_Φ κ : ℝ}
    (hL : 0 < L) (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : T ^ 2 * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → gaussCurv2D μ (mk2 x y) ≤ κ)
    (hμ_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → Real.exp (-μ (mk2 x y)) ≤ M_μ)
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquareEps (L / 2) μ) (hesc : HasUniformEscapeTimeEps L T μ)
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₀ q i j)) (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₁ q i j)) (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun q => A₂₁ q i j)) (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun q => Φ₂ q i j))
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) →
      A₁₀ q = 0 ∧ A₁₁ q = 0 ∧ Φ₁ q = 0 ∧ A₂₀ q = 0 ∧ A₂₁ q = 0 ∧ Φ₂ q = 0)
    (hA₁_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    (hscat : HasEqualNAScatteringDataEps L T μ A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂) :
    ∃ g : R2 → MatR m,
      (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
      (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
      (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
      (∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * A₂₀ (mk2 x y) ∧
        Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * A₂₁ (mk2 x y) ∧
        Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ) := ⟨hW_c3.1, hW_c3.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naScattering_posCurv_2D_gaugeEquiv_zeroHyp
    hL hMμ hMA hMΦ hsmall hμ hK hμ_bd hM hKLip hW' (toExtGeoConvex hM hKLip hconv) (toExtEscape hM hKLip hesc)
    hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂ hsupp hA₁_bd hA₂_bd hΦ₁_bd hΦ₂_bd (toExtScat hM hKLip hscat)

theorem naScattering_posCurv_3d_cube_zero_hyp {m : ℕ} {L T M_μ M_A M_Φ κ : ℝ}
    (hL : 0 < L) (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : T ^ 2 * (naSmoothMeffSq M_μ M_A M_Φ + κ) < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → gaussCurv2D μ (mk2 x y) ≤ κ)
    (hμ_bd : ∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → Real.exp (-μ (mk2 x y)) ≤ M_μ)
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquareEps (L / 2) μ) (hesc : HasUniformEscapeTimeEps L T μ)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₀ p i j)) (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₂ p i j)) (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₀ p i j)) (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₂ p i j)) (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₂ p i j))
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      A₁₀ p = 0 ∧ A₁₁ p = 0 ∧ A₁₂ p = 0 ∧ Φ₁ p = 0 ∧ A₂₀ p = 0 ∧ A₂₁ p = 0 ∧ A₂₂ p = 0 ∧ Φ₂ p = 0)
    (hA₁_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hscat_z : ∀ z ∈ Icc (-L / 2) (L / 2), HasEqualNAScatteringDataEps L T μ
      (fun q => A₁₀ (mk3 (q 0) (q 1) z)) (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z))
      (fun q => A₂₀ (mk3 (q 0) (q 1) z)) (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)))
    (hscat_x : ∀ x ∈ Icc (-L / 2) (L / 2), HasEqualNAScatteringDataEps L T μ
      (fun q => A₁₁ (mk3 x (q 0) (q 1))) (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1)))
      (fun q => A₂₁ (mk3 x (q 0) (q 1))) (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1)))) :
    ∃ g : R3 → MatR m,
      (∀ y z : ℝ, y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
      (∀ x z : ℝ, x ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
      (∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
      (∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) + A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
        Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) + A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
        Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j) (Icc (-L / 2) (L / 2)) z) + A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
        Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ) := ⟨hW_c3.1, hW_c3.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.naScattering_posCurv_3D_cube_gaugeEquiv_zeroHyp
    hL hMμ hMA hMΦ hsmall hμ hK hμ_bd hM hKLip hW' (toExtGeoConvex hM hKLip hconv) (toExtEscape hM hKLip hesc)
    hA₁₀ hA₁₁ hA₁₂ hΦ₁ hA₂₀ hA₂₁ hA₂₂ hΦ₂ hsupp hA₁_xy hA₂_xy hA₁_yz hA₂_yz hΦ₁_bd hΦ₂_bd
    (fun z hz => toExtScat hM hKLip (hscat_z z hz)) (fun x hx => toExtScat hM hKLip (hscat_x x hx))

theorem naScattering_curved_3d_cube_zero_hyp {m : ℕ} {ε L M_A M_Φ : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) ^ 2 * naSmoothMeffSq 1 M_A M_Φ < 1)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₀ p i j)) (hA₁₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₁₂ p i j)) (hΦ₁ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₀ p i j)) (hA₂₁ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, ContDiff ℝ 3 (fun p => A₂₂ p i j)) (hΦ₂ : ∀ i j, ContDiff ℝ 3 (fun p => Φ₂ p i j))
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      A₁₀ p = 0 ∧ A₁₁ p = 0 ∧ A₁₂ p = 0 ∧ Φ₁ p = 0 ∧ A₂₀ p = 0 ∧ A₂₁ p = 0 ∧ A₂₂ p = 0 ∧ Φ₂ p = 0)
    (hA₁_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hscat_z : ∀ z ∈ Icc (-L / 2) (L / 2), HasEqualNAScatteringDataEps L
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) (hypConfFactor ε)
      (fun q => A₁₀ (mk3 (q 0) (q 1) z)) (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z))
      (fun q => A₂₀ (mk3 (q 0) (q 1) z)) (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)))
    (hscat_x : ∀ x ∈ Icc (-L / 2) (L / 2), HasEqualNAScatteringDataEps L
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) (hypConfFactor ε)
      (fun q => A₁₁ (mk3 x (q 0) (q 1))) (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1)))
      (fun q => A₂₁ (mk3 x (q 0) (q 1))) (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1)))) :
    ∃ g : R3 → MatR m,
      (∀ y z : ℝ, y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
      (∀ x z : ℝ, x ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) → g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
      (∀ x y : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
      (∀ x y z : ℝ, x ∈ Icc (-L / 2) (L / 2) → y ∈ Icc (-L / 2) (L / 2) → z ∈ Icc (-L / 2) (L / 2) →
        Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) + A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
        Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) + A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
        Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j) (Icc (-L / 2) (L / 2)) z) + A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
        Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  obtain ⟨M₀, K₀, hM₀, hK₀, _, _, _, _⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.hypConfFactor_satisfies_flow_hypotheses hε hε_le hL
  exact MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.naScattering_curved_3D_cube_gaugeEquiv_zeroHyp
    hε hε_le hL hMA hMΦ hsmall hM₀ hK₀ hA₁₀ hA₁₁ hA₁₂ hΦ₁ hA₂₀ hA₂₁ hA₂₂ hΦ₂ hsupp
    hA₁_xy hA₂_xy hA₁_yz hA₂_yz hΦ₁_bd hΦ₂_bd
    (fun z hz => toExtScat hM₀ hK₀ (hscat_z z hz)) (fun x hx => toExtScat hM₀ hK₀ (hscat_x x hx))

theorem naScattering_orthogonal_preservation_3d {m : ℕ} {L : ℝ} (hL : 0 < L)
    {A₁₀ A₂₀ g : R3 → MatR m}
    (hA₁_skew : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2), (A₁₀ (mk3 x y z)).transpose = -A₁₀ (mk3 x y z))
    (hA₂_skew : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2), (A₂₀ (mk3 x y z)).transpose = -A₂₀ (mk3 x y z))
    (hg : ∀ z ∈ Icc (-L / 2) (L / 2), ∀ i j, ContDiff ℝ 1 (fun q : R2 => g (mk3 (q 0) (q 1) z) i j))
    (hg_bdry : ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2), g (mk3 (-L / 2) y z) = 1)
    (hint0 : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => d2 0 (fun q => g (mk3 (q 0) (q 1) z) i j) (mk2 x y)) + A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z)) :
    ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
      (g (mk3 x y z)).transpose * g (mk3 x y z) = 1 ∧ g (mk3 x y z) * (g (mk3 x y z)).transpose = 1 :=
  MathlibExt.Analysis.Scattering.NonAbelianCurvedScatteringRigidity3D.naScattering_orthogonal_preservation_3D
    hL hA₁_skew hA₂_skew hg hg_bdry hint0

theorem concrete_posCurv_nonabelian_so3_witness_3d :
    ∃ (A₀ A₁ : R3 → MatR 3),
      (1 / 100 : ℝ) < gaussCurv2D posBumpConfFactor (mk2 0 0) ∧
      (∀ q : R2, gaussCurv2D posBumpConfFactor q ≤ 2 / 125) ∧
      IsBoundedContDiff 3 (geodesicVecField posBumpConfFactor) ∧
      IsGeodesicallyConvexSquareEps (1 / 2) posBumpConfFactor ∧
      HasUniformEscapeTimeEps 1 3 posBumpConfFactor ∧
      (A₀ (mk3 0 0 0) * A₁ (mk3 0 0 0) ≠ A₁ (mk3 0 0 0) * A₀ (mk3 0 0 0)) ∧
      (∀ p : R3, (A₀ p).transpose = -A₀ p ∧ (A₁ p).transpose = -A₁ p) ∧
      ((3 : ℝ) ^ 2 * (naSmoothMeffSq 1 (1 / 500) 0 + 2 / 125) < 1) ∧
      (∀ p : R3, ¬ (|p 0| < 1 / 2 ∧ |p 1| < 1 / 2 ∧ |p 2| < 1 / 2) → A₀ p = 0 ∧ A₁ p = 0) ∧
      (∀ x y z : ℝ, frobSq (A₀ (mk3 x y z)) + frobSq (A₁ (mk3 x y z)) ≤ (1 / 500 : ℝ) ^ 2) ∧
      (∀ i j : Fin 3, ContDiff ℝ 3 (fun p => A₀ p i j) ∧ ContDiff ℝ 3 (fun p => A₁ p i j)) := by
  obtain ⟨A₀, A₁, hK0, hKle, hnc, hskew, hsm, hsupp, hfrob, hcd⟩ :=
    MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.concrete_posCurv_nonabelian_scattering_witness_3D
  obtain ⟨M, K, hM, hKLip, hW, _, _, hconv, hesc⟩ :=
    MathlibExt.Analysis.Scattering.NonAbelianPositiveCurvScatteringRigidity3D.posBumpConfFactor_satisfies_flow_hypotheses
  exact ⟨A₀, A₁, hK0, hKle, ⟨hW.1, hW.2⟩, fromExtGeoConvex hM hKLip hconv, fromExtEscape hM hKLip hesc,
    hnc, hskew, hsm, hsupp, hfrob, hcd⟩

end CurvedNonAbelian

/-! ### Positive-Curvature Magnetic X-Ray & Boundary-Action Deformation Rigidity in 2D/3D (K_mag > 0, kappa * T^2 < 1 — DPSU 2007) -/

namespace MagneticLensAction
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace NNReal

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)

noncomputable def hypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  ε * Real.log (1 + (q 0) ^ 2 + (q 1) ^ 2)

noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

noncomputable def vfXperp (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (-Real.sin (p 2) * dR 0 u p + Real.cos (p 2) * dR 1 u p -
      (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) * dR 2 u p)

noncomputable def magCurv2D (μ lam : R2 → ℝ) (p : R3) : ℝ :=
  gaussCurv2D μ (xy2 p) - vfXperp μ (fun z => lam (xy2 z)) p + (lam (xy2 p)) ^ 2

noncomputable def oneFormEval (μ α₀ α₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (α₀ (xy2 p) * Real.cos (p 2) + α₁ (xy2 p) * Real.sin (p 2))

noncomputable def magGeodesicVecField (μ lam : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) + lam (xy2 p))

noncomputable def odeFlowEps (W : R3 → R3) (t : ℝ) (p : R3) : R3 :=
  Classical.epsilon (fun γ : ℝ → R3 => γ 0 = p ∧ ∀ s, HasDerivAt γ (W (γ s)) s) t

def IsBoundedContDiff (n : ℕ) (W : R3 → R3) : Prop :=
  ContDiff ℝ n W ∧ ∀ k ≤ n, ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ k W x‖ ≤ C

def IsMagConvexSquareEps (a : ℝ) (μ lam : R2 → ℝ) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₁ p) 0| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₁ p) 1| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₂ p) 0| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₂ p) 1| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 0| < a ∧
      |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 1| < a

def HasUniformMagEscapeTimeEps (L T : ℝ) (μ lam : R2 → ℝ) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 0| < L / 2 ∧
      |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 1| < L / 2)

noncomputable def magCurveAction2D (μ α₀ α₁ : R2 → ℝ) (γ : ℝ → R2) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (Real.exp (μ (γ t)) * ‖deriv γ t‖ +
      α₀ (γ t) * deriv (fun τ => γ τ 0) t + α₁ (γ t) * deriv (fun τ => γ τ 1) t)

noncomputable def posMagPot1 (A ω : ℝ) (q : R2) : ℝ :=
  A * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2

noncomputable def posMagField (ε A ω : ℝ) (q : R2) : ℝ :=
  Real.exp (-2 * hypConfFactor ε q) *
    (A * ω * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 +
      4 * A * q 0 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3)

section Bridge

private lemma magFlowEps_eq {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (t : ℝ) (p : R3) :
    odeFlowEps (magGeodesicVecField μ lam) t p =
      MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hK t p := by
  have hex : ∃ γ : ℝ → R3, γ 0 = p ∧ ∀ s, HasDerivAt γ (magGeodesicVecField μ lam (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hK s p,
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_zero hM hK p,
      fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_hasDerivAt hM hK p s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique hM hK hspec.1 hspec.2 t

private lemma toExtMagConvex {a : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : IsMagConvexSquareEps a μ lam) :
    MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.IsMagConvexSquare a hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [magFlowEps_eq hM hK t₁ p]) (by rwa [magFlowEps_eq hM hK t₁ p])
    (by rwa [magFlowEps_eq hM hK t₂ p]) (by rwa [magFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [← magFlowEps_eq hM hK t p]; exact hres.1,
    by rw [← magFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma fromExtMagConvex {a : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.IsMagConvexSquare a hM hK) :
    IsMagConvexSquareEps a μ lam := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [← magFlowEps_eq hM hK t₁ p]) (by rwa [← magFlowEps_eq hM hK t₁ p])
    (by rwa [← magFlowEps_eq hM hK t₂ p]) (by rwa [← magFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [magFlowEps_eq hM hK t p]; exact hres.1,
    by rw [magFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma toExtMagEscape {L T : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : HasUniformMagEscapeTimeEps L T μ lam) :
    MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.HasUniformMagEscapeTime L T hM hK := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [magFlowEps_eq hM hK t p] at hres

private lemma fromExtMagEscape {L T : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.HasUniformMagEscapeTime L T hM hK) :
    HasUniformMagEscapeTimeEps L T μ lam := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [← magFlowEps_eq hM hK t p] at hres

end Bridge

theorem magnetic_xray_injective_positive_curv_2d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1) {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquareEps (L / 2) μ lam) (hesc : HasUniformMagEscapeTimeEps L T μ lam)
    {f α₀ α₁ : R2 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ α₀ q = 0 ∧ α₁ q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, (f (xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) +
        oneFormEval μ α₀ α₁ (odeFlowEps (magGeodesicVecField μ lam) t p)) = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam) :=
    ⟨hW.1, hW.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magnetic_xray_injective_positive_curv_2D
    hL hκ hsmall hμ hlam hK hM hKLip hW' (toExtMagConvex hM hKLip hconv) (toExtMagEscape hM hKLip hesc)
    hf hα₀ hα₁ hsupp fun p hp0 hp1 => by
      have heq : (fun t => f (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval μ α₀ α₁
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
          (fun t => f (xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) +
            oneFormEval μ α₀ α₁ (odeFlowEps (magGeodesicVecField μ lam) t p)) := by
        funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
      exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)

theorem mag_boundary_action_deformation_rigidity_positive_curv_2d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {μ_s α₀_s α₁_s : ℝ × R2 → ℝ} (hμ_s : ContDiff ℝ 1 μ_s) (hα₀_s : ContDiff ℝ 1 α₀_s) (hα₁_s : ContDiff ℝ 1 α₁_s)
    {μ α₀ α₁ lam f β₀ β₁ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀) (hβ₁ : ContDiff ℝ 3 β₁)
    (hμ0 : ∀ q, μ_s (0, q) = μ q) (hα₀0 : ∀ q, α₀_s (0, q) = α₀ q) (hα₁0 : ∀ q, α₁_s (0, q) = α₁ q)
    (hfs : ∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f q)
    (hβ₀s : ∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ q)
    (hβ₁s : ∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ q)
    (hlam_eq : ∀ q : R2, lam q = Real.exp (-2 * μ q) * (d2 1 α₀ q - d2 0 α₁ q))
    (hK : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquareEps (L / 2) μ lam) (hesc : HasUniformMagEscapeTimeEps L T μ lam)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ β₀ q = 0 ∧ β₁ q = 0)
    (hstat : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
        (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) ∧
        (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
        deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
          (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ β₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ β₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam) :=
    ⟨hW.1, hW.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magBoundaryAction_deformation_rigidity_positive_curv_2D
    hL hκ hsmall hμ_s hα₀_s hα₁_s hμ hlam hf hβ₀ hβ₁ hμ0 hα₀0 hα₁0 hfs hβ₀s hβ₁s hlam_eq hK
    hM hKLip hW' (toExtMagConvex hM hKLip hconv) (toExtMagEscape hM hKLip hesc) hsupp fun p hp0 hp1 => by
      obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
      exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩

theorem magnetic_xray_injective_positive_curv_3d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f α₀ α₁ α₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) → f p = 0 ∧ α₀ p = 0 ∧ α₁ p = 0 ∧ α₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
      IsMagConvexSquareEps (L / 2) (μZ z) (lamZ z) ∧ HasUniformMagEscapeTimeEps L T (μZ z) (lamZ z) ∧
      ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
        ∫ t in (-T)..T, (f (mk3 (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
      IsMagConvexSquareEps (L / 2) (μX x) (lamX x) ∧ HasUniformMagEscapeTimeEps L T (μX x) (lamX x) ∧
      ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
        ∫ t in (-T)..T, (f (mk3 x (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ HasDerivAt (fun s => ψ (mk3 s y z)) (α₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (α₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z)) (Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  refine MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magnetic_xray_injective_positive_curv_3D
    (T := T) hL hκ hsmall hf hα₀ hα₁ hα₂ hsupp (μZ := μZ) (lamZ := lamZ) ?_ (μX := μX) (lamX := lamX) ?_
  · intro z hz
    obtain ⟨hμ, hlam, hK, hW, hconv, hesc, hxray⟩ := hZ z hz
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μZ z) (lamZ z)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW', toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc,
      fun p hp0 hp1 => ?_⟩
    have heq : (fun t => f (mk3 (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 0)
          (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 1) z) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval (μZ z)
            (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
        (fun t => f (mk3 (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) := by
      funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
    exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)
  · intro x hx
    obtain ⟨hμ, hlam, hK, hW, hconv, hesc, hxray⟩ := hX x hx
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μX x) (lamX x)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW', toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc,
      fun p hp0 hp1 => ?_⟩
    have heq : (fun t => f (mk3 x (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 0)
          (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 1)) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval (μX x)
            (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
        (fun t => f (mk3 x (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) := by
      funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
    exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)

theorem mag_boundary_action_deformation_rigidity_positive_curv_3d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f β₀ β₁ β₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀) (hβ₁ : ContDiff ℝ 3 β₁) (hβ₂ : ContDiff ℝ 3 β₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) → f p = 0 ∧ β₀ p = 0 ∧ β₁ p = 0 ∧ β₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μZ z q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, lamZ z q = Real.exp (-2 * μZ z q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
        IsMagConvexSquareEps (L / 2) (μZ z) (lamZ z) ∧ HasUniformMagEscapeTimeEps L T (μZ z) (lamZ z) ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μX x q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₁ (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₂ (mk3 x (q 0) (q 1))) ∧
        (∀ q, lamX x q = Real.exp (-2 * μX x q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
        IsMagConvexSquareEps (L / 2) (μX x) (lamX x) ∧ HasUniformMagEscapeTimeEps L T (μX x) (lamX x) ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ HasDerivAt (fun s => ψ (mk3 s y z)) (β₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (β₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (β₂ (mk3 x y z)) (Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  refine MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magBoundaryAction_deformation_rigidity_positive_curv_3D
    (T := T) hL hκ hsmall hf hβ₀ hβ₁ hβ₂ hsupp (μZ := μZ) (lamZ := lamZ) ?_ (μX := μX) (lamX := lamX) ?_
  · intro z hz
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, hμs, hα0s, hα1s, hμ0, hα00, hα10,
      hfs, hβ0s, hβ1s, hlam_eq, hW, hconv, hesc, hstat⟩ := hZ z hz
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μZ z) (lamZ z)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ0s, hβ1s, hlam_eq, hW',
      toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩
  · intro x hx
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, hμs, hα0s, hα1s, hμ0, hα00, hα10,
      hfs, hβ1s, hβ2s, hlam_eq, hW, hconv, hesc, hstat⟩ := hX x hx
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μX x) (lamX x)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ1s, hβ2s, hlam_eq, hW',
      toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩

theorem concrete_positive_magnetic_curvature_witness :
    let ε : ℝ := 1 / 500
    let A : ℝ := 1 / 10000
    let ω : ℝ := 10
    let μ : R2 → ℝ := hypConfFactor ε
    let lam : R2 → ℝ := posMagField ε A ω
    let T : ℝ := Real.sqrt (32 * (1 : ℝ) ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * (1 : ℝ) ^ 2))) + 1
    (0 < magCurv2D μ lam (mk3 0 0 (Real.pi / 2))) ∧
    (lam (mk2 (Real.pi / 20) 0) ≠ 0) ∧
    (∀ q : R2, lam q = Real.exp (-2 * μ q) * (d2 1 (fun _ : R2 => (0 : ℝ)) q - d2 0 (posMagPot1 A ω) q)) ∧
    ((9 / 500 : ℝ) * T ^ 2 < 1) ∧
    (∀ p : R3, magCurv2D μ lam p ≤ 9 / 500) ∧
    IsBoundedContDiff 3 (magGeodesicVecField μ lam) ∧
    IsMagConvexSquareEps ((1 : ℝ) / 2) μ lam ∧
    HasUniformMagEscapeTimeEps 1 T μ lam := by
  have hw := MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.concrete_positive_mag_curv_witness
  obtain ⟨M, K, hM, hKLip, hW, hconv, hesc⟩ := hw.2.2.2.2.2
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, ⟨hW.1, hW.2⟩,
    fromExtMagConvex hM hKLip hconv, fromExtMagEscape hM hKLip hesc⟩

end MagneticLensAction

/-! ### Non-Abelian X-Ray Transform: Curved Matrix Pestov (2D/3D), Global Real-Analytic Gauge Equivalence (d >= 2) & SU(2) Witness (Novikov 2002, PSU 2012, PSUZ 2019) -/

namespace NonAbelianXRay
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 := Ed 2
abbrev R3 := Ed 3
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
    (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)
def frobSq {m : ℕ} (M : MatR m) : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2
noncomputable def matVfX {m : ℕ} (μ : R2 → ℝ) (U : R3 → MatR m) (p : R3) : MatR m := fun i j => vfX μ (fun z => U z i j) p
def IsMatPestovAdmissible {m : ℕ} (L : ℝ) (U : R3 → MatR m) : Prop := ∀ i j : Fin m, IsPestovAdmissible L (fun p => U p i j)
noncomputable def matConnEval2D {m : ℕ} (μ : R2 → ℝ) (A₀ A₁ Φ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)) + Φ (xy2 p)
noncomputable def naSmoothMeffSq (M_μ M_A M_Φ : ℝ) : ℝ := 8 * ((2 * Real.pi) ^ 2 + 2) * M_μ ^ 2 * M_A ^ 2 + 16 * M_Φ ^ 2

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ := 1 / 2 * ⟪q.2, G q.1 q.2⟫
noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))
noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))
noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d := (momGrad H q, -posGrad H q)
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) := ⟨R, R + 1, hR, by linarith⟩
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q
noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

structure NAConnection (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  A : Ed d → Ed d →L[ℝ] R
  Φ : Ed d → R
  smoothA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A
  smoothΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ

structure NAGauge (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  u : Ed d → R
  uInv : Ed d → R
  smoothU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u
  smoothUInv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uInv
  mul_inv : ∀ x, u x * uInv x = 1
  inv_mul : ∀ x, uInv x * u x = 1

noncomputable def atten {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (G : Ed d → Ed d →L[ℝ] Ed d) (C : NAConnection d R) (q : Phase d) : R := C.A q.1 (G q.1 q.2) + C.Φ q.1
noncomputable def naTransportEps {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (G : Ed d → Ed d →L[ℝ] Ed d) {R₀ : ℝ} (hR : 0 < R₀) (C : NAConnection d R) (q : Phase d) (t : ℝ) : R :=
  Classical.epsilon (fun U : ℝ → R => U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s) t
noncomputable def gaugePullback {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (g : NAGauge d R) (C : NAConnection d R) : NAConnection d R where
  A x := (ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (fderiv ℝ g.u x) +
    ((ContinuousLinearMap.mul ℝ R).flip (g.u x)).comp ((ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (C.A x))
  Φ x := g.uInv x * C.Φ x * g.u x
  smoothA := ((ContinuousLinearMap.mul ℝ R).contDiff.comp g.smoothUInv |>.clm_comp (g.smoothU.fderiv_right (by simp))).add
    ((((ContinuousLinearMap.mul ℝ R).flip).contDiff.comp g.smoothU).clm_comp (((ContinuousLinearMap.mul ℝ R).contDiff.comp g.smoothUInv).clm_comp C.smoothA))
  smoothΦ := (g.smoothUInv.mul C.smoothΦ).mul g.smoothU
def gaugeInv {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (g : NAGauge d R) : NAGauge d R where
  u := g.uInv; uInv := g.u; smoothU := g.smoothUInv; smoothUInv := g.smoothU; mul_inv := g.inv_mul; inv_mul := g.mul_inv
def gaugeComp {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (g₁ g₂ : NAGauge d R) : NAGauge d R where
  u x := g₁.u x * g₂.u x; uInv x := g₂.uInv x * g₁.uInv x
  smoothU := g₁.smoothU.mul g₂.smoothU; smoothUInv := g₂.smoothUInv.mul g₁.smoothUInv
  mul_inv x := by rw [mul_assoc, ← mul_assoc (g₂.u x), g₂.mul_inv, one_mul, g₁.mul_inv]
  inv_mul x := by rw [mul_assoc, ← mul_assoc (g₁.uInv x), g₁.inv_mul, one_mul, g₂.inv_mul]

abbrev Op4 := Ed 4 →L[ℝ] Ed 4
noncomputable def su2GenI : Op4 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0, -(x 3), x 2]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
noncomputable def su2GenJ : Op4 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 ![-(x 2), x 3, x 0, -(x 1)]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
noncomputable def su2WitnessConn : NAConnection 3 Op4 where
  A _ := (innerSL ℝ (WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ))).smulRight su2GenI
  Φ _ := su2GenJ; smoothA := contDiff_const; smoothΦ := contDiff_const
noncomputable def su2WitnessGauge : NAGauge 3 Op4 where
  u x := Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) + Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  uInv x := Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) - Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  smoothU := ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const)
  smoothUInv := ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const)
  mul_inv x := by
    have hcs := Real.cos_sq_add_sin_sq ((Real.pi / 2) * (1 - ⟪x, x⟫))
    rw [real_inner_self_eq_norm_sq] at hcs
    ext v i; fin_cases i
    · simp [su2GenI]; linear_combination v.ofLp 0 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 1 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 2 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 3 * hcs
  inv_mul x := by
    have hcs := Real.cos_sq_add_sin_sq ((Real.pi / 2) * (1 - ⟪x, x⟫))
    rw [real_inner_self_eq_norm_sq] at hcs
    ext v i; fin_cases i
    · simp [su2GenI]; linear_combination v.ofLp 0 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 1 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 2 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 3 * hcs

section Bridge

private lemma toExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G :=
  ⟨hG.smooth, hG.symm, hG.pos⟩

private def toExtConn {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (C : NAConnection d R) : MathlibExt.Analysis.Scattering.NonAbelianXRay3D.NAConnection d R :=
  ⟨C.A, C.Φ, C.smoothA, C.smoothΦ⟩

private def toExtGauge {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (g : NAGauge d R) : MathlibExt.Analysis.Scattering.NonAbelianXRay3D.NAGauge d R :=
  ⟨g.u, g.uInv, g.smoothU, g.smoothUInv, g.mul_inv, g.inv_mul⟩

private lemma hamFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (metricHam G) hR t q =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG hR t q := by
  set hH := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth
  set hc := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (metricHam G) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

private lemma naTransportEps_eq {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R₀ : ℝ} (hR : 0 < R₀) (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    naTransportEps G hR C q t =
      MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q t := by
  have hflow : ∀ s, atten G C (hamFlowEps (metricHam G) hR s q) =
      MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s := fun s => by
    rw [hamFlowEps_eq hG hR s q]
    rfl
  have hex : ∃ U : ℝ → R,
      U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s := by
    refine ⟨MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q, ?_, fun s => ?_⟩
    · simp only [MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport,
        MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_zero]
    · rw [hflow s]
      exact MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_hasDerivAt hG hR (toExtConn C) q s
  have hspec := Classical.epsilon_spec hex
  set U := Classical.epsilon (fun U : ℝ → R =>
    U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s)
  set V := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q
  have hZ0 : (fun s => U s - V s) 0 = 0 := by
    simp only [hspec.1, V, MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport,
      MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_zero, sub_self]
  have hL : Continuous (fun s => -MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s) :=
    (MathlibExt.Analysis.Scattering.NonAbelianXRay3D.continuous_attenAlong hG hR (toExtConn C) q).neg
  have hZd : ∀ s, HasDerivAt (fun τ => U τ - V τ)
      ((-MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s) * (U s - V s) +
        (U s - V s) * (0 : R)) s := fun s => by
    have h1 := hspec.2 s
    rw [hflow s] at h1
    have h2 := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_hasDerivAt hG hR (toExtConn C) q s
    convert h1.sub h2 using 1
    simp only [mul_zero, add_zero, mul_sub]
    rfl
  have hzero := MathlibExt.Analysis.ODE.LinearMatrixODE.twoSidedLinearODE_eq_zero_univ hL continuous_const hZd hZ0 t
  exact sub_eq_zero.mp hzero

end Bridge

theorem nonabelian_smooth_curved_2d_gauge_equiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), gaussCurv2D μ (mk2 x y) ≤ 0)
    (hμ_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), Real.exp (-μ (mk2 x y)) ≤ M_μ)
    (hPoinc : ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L μ v ≤ C_P * smNormSq L μ (vfX μ v))
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun q => A₁₀ q i j)) (hA₁₁ : ∀ i j, Continuous (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, Continuous (fun q => Φ₁ q i j)) (hA₂₀ : ∀ i j, Continuous (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, Continuous (fun q => A₂₁ q i j)) (hΦ₂ : ∀ i j, Continuous (fun q => Φ₂ q i j))
    (hA₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    {U : R3 → MatR m} (hU : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j))
    (hadm : IsMatPestovAdmissible L U)
    (hPDE : ∀ p : R3, matVfX μ U p =
      -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) + (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p)) :
    let g : R2 → MatR m := fun q => 1 + U (mk3 (q 0) (q 1) 0)
    (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
    (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
    (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₀ (mk2 x y) ∧
      Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₁ (mk2 x y) ∧
      Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  have hres :=
    MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_curved_2D_gaugeEquiv
      hL hMμ hMA hMΦ hsmall hμ (fun x y hx hy => hK x hx y hy) (fun x y hx hy => hμ_bd x hx y hy)
      hPoinc hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂
      (fun x y hx hy => hA₁_bd x hx y hy) (fun x y hx hy => hA₂_bd x hx y hy)
      (fun x y hx hy => hΦ₁_bd x hx y hy) (fun x y hx hy => hΦ₂_bd x hx y hy)
      hU hadm hPDE
  exact ⟨hres.1, hres.2.1, hres.2.2.1, fun x hx y hy => hres.2.2.2 x y hx hy⟩

theorem nonabelian_smooth_3d_cube_gauge_equiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun p => A₁₀ p i j)) (hA₁₁ : ∀ i j, Continuous (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, Continuous (fun p => A₁₂ p i j)) (hΦ₁ : ∀ i j, Continuous (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, Continuous (fun p => A₂₀ p i j)) (hA₂₁ : ∀ i j, Continuous (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, Continuous (fun p => A₂₂ p i j)) (hΦ₂ : ∀ i j, Continuous (fun p => Φ₂ p i j))
    (hA₁_xy : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    {μz νx : ℝ → R2 → ℝ} (hμz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (μz z))
    (hνx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (νx x))
    (hKz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D (μz z) (mk2 x y) ≤ 0)
    (hKx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D (νx x) (mk2 y z) ≤ 0)
    (hμz_bd : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      Real.exp (-μz z (mk2 x y)) ≤ M_μ)
    (hνx_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      Real.exp (-νx x (mk2 y z)) ≤ M_μ)
    (hPz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (μz z) v ≤ C_P * smNormSq L (μz z) (vfX (μz z) v))
    (hPx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (νx x) v ≤ C_P * smNormSq L (νx x) (vfX (νx x) v))
    {Uz Vx : ℝ → R3 → MatR m}
    (hUz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Uz z p i j))
    (hVx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Vx x p i j))
    (hadm_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Uz z))
    (hadm_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Vx x))
    (hPDE_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (μz z) (Uz z) p =
        -(matConnEval2D (μz z) (fun q => A₁₀ (mk3 (q 0) (q 1) z))
            (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) * (1 + Uz z p) +
          (1 + Uz z p) * (matConnEval2D (μz z) (fun q => A₂₀ (mk3 (q 0) (q 1) z))
            (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p))
    (hPDE_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (νx x) (Vx x) p =
        -(matConnEval2D (νx x) (fun q => A₁₁ (mk3 x (q 0) (q 1)))
            (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) * (1 + Vx x p) +
          (1 + Vx x p) * (matConnEval2D (νx x) (fun q => A₂₁ (mk3 x (q 0) (q 1)))
            (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p)) :
    let g : R3 → MatR m := fun p => 1 + Uz (p 2) (mk3 (p 0) (p 1) 0)
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x y z) = 1 + Vx x (mk3 y z 0)) ∧
    (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) +
          A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
      Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) +
          A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
      Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j) (Set.Icc (-L / 2) (L / 2)) z) +
          A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
      Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  have hres :=
    MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_3D_cube_gaugeEquiv
      hL hMμ hMA hMΦ hsmall hA₁₀ hA₁₁ hA₁₂ hΦ₁ hA₂₀ hA₂₁ hA₂₂ hΦ₂
      (fun x y z hx hy hz => hA₁_xy x hx y hy z hz) (fun x y z hx hy hz => hA₂_xy x hx y hy z hz)
      (fun x y z hx hy hz => hA₁_yz x hx y hy z hz) (fun x y z hx hy hz => hA₂_yz x hx y hy z hz)
      (fun x y z hx hy hz => hΦ₁_bd x hx y hy z hz) (fun x y z hx hy hz => hΦ₂_bd x hx y hy z hz)
      hμz hνx (fun z hz x y hx hy => hKz z hz x hx y hy) (fun x hx y z hy hz => hKx x hx y hy z hz)
      (fun z hz x y hx hy => hμz_bd z hz x hx y hy) (fun x hx y z hy hz => hνx_bd x hx y hy z hz)
      hPz hPx hUz hVx hadm_z hadm_x hPDE_z hPDE_x
  exact ⟨fun x hx y hy z hz => hres.1 x y z hx hy hz,
    fun y hy z hz => hres.2.1 y z hy hz,
    fun x hx z hz => hres.2.2.1 x z hx hz,
    fun x hx y hy => hres.2.2.2.1 x y hx hy,
    fun x hx y hy z hz => hres.2.2.2.2 x y z hx hy hz⟩

theorem nonabelian_global_analytic_gauge_equiv_nd {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1) (C₁ C₂ : NAConnection d R) (g₁ g₂ : NAGauge d R)
    (hg₁_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₁.u y = 1) (hg₂_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₂.u y = 1)
    (hA₁n : ∀ x : Ed d, (gaugePullback g₁ C₁).A x e₀ = 0)
    (hA₂n : ∀ x : Ed d, (gaugePullback g₂ C₂).A x e₀ = 0)
    (hA_ana : ∀ y v : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => ((gaugePullback g₁ C₁).A (y + r • e₀) - (gaugePullback g₂ C₂).A (y + r • e₀)) v) Set.univ)
    (hΦ_ana : ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => (gaugePullback g₁ C₁).Φ (y + r • e₀) - (gaugePullback g₂ C₂).Φ (y + r • e₀)) Set.univ)
    {W : Ed d → Ed d → R} (hW_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Phase d => W p.1 p.2))
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ - W x ξ * (C₂.A x ξ + C₂.Φ x) = 0)
    (hbd : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W y ξ = 1) :
    let g := gaugeComp g₁ (gaugeInv g₂)
    (∀ y : Ed d, ⟪y, e₀⟫ = 0 → g.u y = 1) ∧
    (∀ x : Ed d, C₂.A x = (gaugePullback g C₁).A x ∧ C₂.Φ x = (gaugePullback g C₁).Φ x) :=
  MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.naFlatTransport_globalAnalytic_gaugeEquiv
    hd he₀ (toExtConn C₁) (toExtConn C₂) (toExtGauge g₁) (toExtGauge g₂)
    hg₁_bd hg₂_bd hA₁n hA₂n hA_ana hΦ_ana hW_smooth hPDE hbd

theorem nonabelian_su2_unitary_scattering_witness
    {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀) :
    let C₁ := su2WitnessConn
    let C₂ := gaugePullback su2WitnessGauge su2WitnessConn
    (∃ v : Ed 3, C₁.A 0 v * C₁.Φ 0 ≠ C₁.Φ 0 * C₁.A 0 v) ∧
    C₂.Φ 0 ≠ C₁.Φ 0 ∧
    (∀ q : Phase 3, ∀ t : ℝ,
      star (naTransportEps G hR C₁ q t) * naTransportEps G hR C₁ q t = 1 ∧
      naTransportEps G hR C₁ q t * star (naTransportEps G hR C₁ q t) = 1) ∧
    (∀ q : Phase 3, metricHam G q ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) →
      ∀ T : ℝ, 0 ≤ T →
      (∀ s ∈ Set.Icc 0 T, ‖(hamFlowEps (metricHam G) hR s q).1‖ ≤ R₀) →
      ‖q.1‖ = 1 → ‖(hamFlowEps (metricHam G) hR T q).1‖ = 1 →
      naTransportEps G hR C₂ q T = naTransportEps G hR C₁ q T) := by
  have : CompleteSpace Op4 := FiniteDimensional.completeSpace ℝ Op4
  let hG' := toExtCometric hG
  have hw := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.nonAbelian_su2_witness hG' hR
  refine ⟨hw.1, hw.2.1, fun q t => ?_, fun q hq T hT hball hq1 hqT => ?_⟩
  · rw [naTransportEps_eq hG' hR su2WitnessConn q t]
    exact hw.2.2.1 q t
  · rw [naTransportEps_eq hG' hR (gaugePullback su2WitnessGauge su2WitnessConn) q T,
        naTransportEps_eq hG' hR su2WitnessConn q T]
    have hball' : ∀ s ∈ Set.Icc 0 T,
        ‖(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG' hR s q).1‖ ≤ R₀ := by
      intro s hs; rw [← hamFlowEps_eq hG' hR s q]; exact hball s hs
    have hqT' : ‖(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG' hR T q).1‖ = 1 := by
      rw [← hamFlowEps_eq hG' hR T q]; exact hqT
    exact hw.2.2.2 q hq T hT hball' hq1 hqT'

end NonAbelianXRay

/-! ### Curved 2D/3D Magnetic Geodesic Flow, Boundary-Action Gauge Invariance & Magnetic Pestov X-Ray Rigidity (DPSU 2007) -/

namespace MagneticXRay
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 := Ed 2
abbrev R3 := Ed 3
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)
noncomputable def vfXperp (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (-Real.sin (p 2) * dR 0 u p + Real.cos (p 2) * dR 1 u p -
      (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) * dR 2 u p)
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)
noncomputable def oneFormEval (μ α₀ α₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (α₀ (xy2 p) * Real.cos (p 2) + α₁ (xy2 p) * Real.sin (p 2))
noncomputable def magVfX (μ lam : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  vfX μ u p + lam (xy2 p) * vfV u p
noncomputable def magCurv2D (μ lam : R2 → ℝ) (p : R3) : ℝ :=
  gaussCurv2D μ (xy2 p) - vfXperp μ (fun z => lam (xy2 z)) p + (lam (xy2 p)) ^ 2

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def flatCometric (d : ℕ) : Ed d → Ed d →L[ℝ] Ed d :=
  fun _ => ContinuousLinearMap.id ℝ (Ed d)
noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫
noncomputable def magHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (A : Ed d → Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2 - A q.1, G q.1 (q.2 - A q.1)⟫
noncomputable def lorentzForm {d : ℕ} (A : Ed d → Ed d) (x u v : Ed d) : ℝ :=
  ⟪fderiv ℝ A x u, v⟫ - ⟪fderiv ℝ A x v, u⟫
noncomputable def lorentzCovec {d : ℕ} (A : Ed d → Ed d) (x v : Ed d) : Ed d :=
  (ContinuousLinearMap.adjoint (fderiv ℝ A x)) v - fderiv ℝ A x v
noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))
noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))
noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d :=
  (momGrad H q, -posGrad H q)
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q
noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t
noncomputable def magGaugeShift {d : ℕ} (ψ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.1, q.2 + gradient ψ q.1)
noncomputable def clmToMat {d : ℕ} (L : Ed d →L[ℝ] Ed d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i
noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))
noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)
noncomputable def pullbackMetric {d : ℕ} (Φ : Ed d → Ed d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x => let J := clmToMat (fderiv ℝ Φ x); Jᵀ * g (Φ x) * J
def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ
noncomputable def magCurveAction {d : ℕ} (g : AnisoMatR d) (A : Ed d → Ed d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  riemCurveLen g γ a b + ∫ t in a..b, ⟪A (γ t), deriv γ t⟫
noncomputable def magBoundaryAction {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (A : Ed d → Ed d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => magCurveAction g A γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})
noncomputable def pullbackVecField {d : ℕ} (Φ : Ed d → Ed d) (A : Ed d → Ed d) (x : Ed d) : Ed d :=
  ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (A (Φ x))
noncomputable def flatCyclotronA (b : ℝ) (x : Ed 3) : Ed 3 :=
  WithLp.toLp 2 (![-(b / 2) * x 1, (b / 2) * x 0, 0] : Fin 3 → ℝ)

section Bridge

private lemma toExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G :=
  ⟨hG.smooth, hG.symm, hG.pos⟩

private lemma magFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (magHam G A) hR t q =
      MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow hG hA hR t q := by
  set hH := MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.contDiff_magHam hG.smooth hA
  set hc := MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.isCoerciveOn_magHam hG hA R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (magHam G A) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

end Bridge

theorem magnetic_lorentz_flow_and_action_gauge_invariance {d : ℕ} :
    (∀ {G : Ed d → Ed d →L[ℝ] Ed d}, IsCometric G → ∀ {A : Ed d → Ed d},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A → ∀ {R : ℝ} (hR : 0 < R) {q : Phase d},
      magHam G A q ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) → ∀ {t : ℝ},
      ‖(hamFlowEps (magHam G A) hR t q).1‖ ≤ R →
      let qt := hamFlowEps (magHam G A) hR t q
      let pt := qt.2 - A qt.1
      HasDerivAt (fun s => (hamFlowEps (magHam G A) hR s q).2 - A (hamFlowEps (magHam G A) hR s q).1)
        (lorentzCovec A qt.1 (G qt.1 pt) - posGrad (metricHam G) (qt.1, pt)) t) ∧
    (∀ {Ω : Set (Ed d)} {Φ Ψ : Ed d → Ed d} {g : AnisoMatR d} {A : Ed d → Ed d} {ψ : Ed d → ℝ}
      {p q : Ed d}, ContDiff ℝ 1 Φ → ContDiff ℝ 1 Ψ → Continuous A → ContDiff ℝ 1 ψ →
      (∀ x, Ψ (Φ x) = x) → (∀ y, Φ (Ψ y) = y) → (∀ x, x ∈ Ω ↔ Φ x ∈ Ω) →
      Φ p = p → Φ q = q → ψ p = 0 → ψ q = 0 →
      magBoundaryAction Ω (pullbackMetric Φ g) (fun x => pullbackVecField Φ A x + gradient ψ x) p q =
        magBoundaryAction Ω g A p q) := by
  refine ⟨?_, ?_⟩
  · intro G hG A hA R hR q hq t ht
    let hG' := toExtCometric hG
    have hfun : (fun s => (hamFlowEps (magHam G A) hR s q).2 - A (hamFlowEps (magHam G A) hR s q).1) =
        (fun s => (MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow hG' hA hR s q).2 -
          A (MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow hG' hA hR s q).1) := by
      funext s; rw [magFlowEps_eq hG' hA hR s q]
    have ht' : ‖(MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow hG' hA hR t q).1‖ ≤ R := by
      rw [← magFlowEps_eq hG' hA hR t q]; exact ht
    dsimp only
    rw [hfun, magFlowEps_eq hG' hA hR t q]
    exact MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow_kineticMomentum_hasDerivAt hG' hA hR hq ht'
  · intro Ω Φ Ψ g A ψ p q hΦ hΨ hA hψ hl hr hΩ hp hq hψp hψq
    exact MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magBoundaryAction_pullback_gauge_invariance
      hΦ hΨ hA hψ hl hr hΩ hp hq hψp hψq

theorem magnetic_xray_stability_2d {L κ C_P : ℝ} (hL : 0 < L) (hCP : 0 ≤ C_P) (hκ : 0 ≤ κ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ C_P * smNormSq L μ (magVfX μ lam (vfV u)))
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    {r : R3 → ℝ} (hr : ContDiff ℝ 1 r) (hr_per : ∀ x y θ, r (mk3 x y (θ + 2 * Real.pi)) = r (mk3 x y θ))
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p) + r p) :
    (1 - κ * C_P) * smNormSq L μ (magVfX μ lam (vfV u)) + smNormSq L μ (fun p => f (xy2 p) - r p) ≤
      smNormSq L μ (vfV r) ∧
    (κ * C_P ≤ 1 →
      Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))) ≤
        (1 / Real.sqrt Real.pi) * Real.sqrt (smNormSq L μ r + smNormSq L μ (vfV r))) :=
  MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magnetic_xray_stability_2D
    hL hCP hκ hμ hlam hK hu hadm hpoinV hf hα₀ hα₁ hr hr_per htrans

theorem magnetic_xray_solenoidal_injective_2d {L κ C_P : ℝ} (hL : 0 < L)
    (hCP : 0 ≤ C_P) (hκ : 0 ≤ κ) (hκCP : κ * C_P < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ C_P * smNormSq L μ (magVfX μ lam (vfV u)))
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p)) :
    let u₀ : R2 → ℝ := fun q => -u (mk3 (q 0) (q 1) 0)
    ContDiff ℝ 3 u₀ ∧ (∀ y, u₀ (mk2 (L / 2) y) = 0 ∧ u₀ (mk2 (-L / 2) y) = 0) ∧
    (∀ x, u₀ (mk2 x (L / 2)) = 0 ∧ u₀ (mk2 x (-L / 2)) = 0) ∧
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 u₀ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 u₀ (mk2 x y) :=
  MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magnetic_xray_solenoidal_injective_2D
    hL hCP hκ hκCP hμ hlam hK hu hadm hpoinV hf hα₀ hα₁ htrans

theorem magnetic_xray_solenoidal_injective_3d {L κ C_P : ℝ} (hL : 0 < L)
    (hCP : 0 ≤ C_P) (hκ : 0 ≤ κ) (hκCP : κ * C_P < 1) {f α₀ α₁ α₂ : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁) (hα₂ : ContDiff ℝ 2 α₂)
    {uZ : ℝ → R3 → ℝ} {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ContDiff ℝ 3 (uZ z) ∧ IsPestovAdmissible L (uZ z) ∧
      smNormSq L (μZ z) (vfV (uZ z)) ≤ C_P * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV (uZ z))) ∧
      ∀ p : R3, magVfX (μZ z) (lamZ z) (uZ z) p =
        -(f (mk3 (p 0) (p 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z)) p))
    {uX : ℝ → R3 → ℝ} {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ContDiff ℝ 3 (uX x) ∧ IsPestovAdmissible L (uX x) ∧
      smNormSq L (μX x) (vfV (uX x)) ≤ C_P * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV (uX x))) ∧
      ∀ p : R3, magVfX (μX x) (lamX x) (uX x) p =
        -(f (mk3 x (p 0) (p 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1))) p)) :
    let ψ : R3 → ℝ := fun p => -uZ (p 2) (mk3 (p 0) (p 1) 0)
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      f (mk3 x y z) = 0 ∧ ψ (mk3 x y z) = -uX x (mk3 y z 0) ∧
      HasDerivAt (fun s => ψ (mk3 s y z)) (α₀ (mk3 x y z)) x ∧
      HasDerivAt (fun s => ψ (mk3 x s z)) (α₁ (mk3 x y z)) y ∧
      HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z)) (Set.Icc (-L / 2) (L / 2)) z) ∧
    (∀ y, ∀ z ∈ Set.Icc (-L / 2) (L / 2), ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
    (∀ x, ∀ z ∈ Set.Icc (-L / 2) (L / 2), ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) :=
  MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magnetic_xray_solenoidal_injective_3D
    hL hCP hκ hκCP hf hα₀ hα₁ hα₂ hZ hX

theorem magnetic_cyclotron_and_neg_curvature_witnesses :
    (∀ {b R : ℝ}, b ≠ 0 → ∀ (hR : 0 < R), 2 / |b| ≤ R → ∀ T : ℝ,
      let q₀ : Phase 3 := (0, b3 0)
      let ψ : Ed 3 → ℝ := fun x => (b / 2) * x 0 * x 1
      lorentzForm (flatCyclotronA b) 0 (b3 0) (b3 1) = b ∧
      (∀ s ∈ Set.Icc 0 T,
        (hamFlowEps (magHam (flatCometric 3) (flatCyclotronA b)) hR s q₀).1 =
          WithLp.toLp 2 (![Real.sin (b * s) / b, (Real.cos (b * s) - 1) / b, 0] : Fin 3 → ℝ)) ∧
      (∀ s : ℝ,
        (hamFlowEps (magHam (flatCometric 3) (fun x => flatCyclotronA b x + gradient ψ x)) hR s
            (magGaugeShift ψ q₀)).1 =
          (hamFlowEps (magHam (flatCometric 3) (flatCyclotronA b)) hR s q₀).1)) ∧
    (let μ : R2 → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
     let lam : R2 → ℝ := fun _ => 1 / 2
     ContDiff ℝ 3 μ ∧ ContDiff ℝ 2 lam ∧
     ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ θ : ℝ,
       magCurv2D μ lam (mk3 x y θ) < 0) := by
  refine ⟨?_, MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.negMagCurv_witness_2D⟩
  intro b R hb hR hR_big T
  have hw := MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.magFlow_flatCyclotronA hb hR hR_big T
  have hGf := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCometric_flat 3
  have hAb := MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D.contDiff_flatCyclotronA b
  let ψ : Ed 3 → ℝ := fun x => (b / 2) * x 0 * x 1
  have hAshift : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => flatCyclotronA b x + gradient ψ x) :=
    hAb.add (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.contDiff_gradient (n := (⊤ : ℕ∞)) (μ := ψ) (by
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 0) :=
        (EuclideanSpace.proj (0 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 1) :=
        (EuclideanSpace.proj (1 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
      exact (contDiff_const.mul h0).mul h1))
  dsimp only
  refine ⟨hw.1, fun s hs => ?_, fun s => ?_⟩
  · exact (congrArg Prod.fst (magFlowEps_eq hGf hAb hR s (0, b3 0))).trans (hw.2.1 s hs)
  · exact (congrArg Prod.fst (magFlowEps_eq hGf hAshift hR s (magGaugeShift ψ (0, b3 0)))).trans
      ((hw.2.2 s).trans (congrArg Prod.fst (magFlowEps_eq hGf hAb hR s (0, b3 0))).symm)

end MagneticXRay
end NonAbelianAndMagneticRigidity3DSuiteChallenge
end
