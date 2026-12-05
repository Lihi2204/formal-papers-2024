module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v1), https://arxiv.org/abs/2410.15211v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15211.ScalarFourier
public import Papers.arxiv_2410_15211.SobolevSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.ZMod.Defs
public import TauCeti.RepresentationTheory.Compact.Circle

import Mathlib.Analysis.PSeries
import TauCeti.RepresentationTheory.Compact.DegreeSum
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.RepresentationTheory.Continuous.Unitary.Equivalence

/-!
# Sobolev Space Errata Counterexamples, Circle Unitary Dual, and Intended-Domain Witnesses

This module formalizes under standard Lean axioms the non-Hilbert Banach counterexamples to the
unrepaired forms of Theorem 7.1(1)–(2) of Yaogan Mensah's paper *Vector Fourier analysis on
compact groups and Assiamoua spaces* (`arXiv:2410.15211v1`), classifies the unitary dual of the
circle group `Multiplicative (AddCircle (1 : ℝ))`, and exhibits joint intended-domain non-vacuity
witnesses on both the non-abelian discrete group $S_3$ (`Equiv.Perm (Fin 3)`) and the infinite
compact connected abelian group `Multiplicative (AddCircle (1 : ℝ))`.

## Main declarations

* `Papers.arxiv_2410_15211.erratum_sobolev_norm_le_non_hilbert_counterexample`: on
  `G = Multiplicative (ZMod 2)`, `A = PiLp 1 (fun _ : Fin 2 ↦ ℂ)`, and `γ = 0`, an explicit
  element `f : SobolevSpace G A γ s` with `‖f‖ = Real.sqrt 2 < 2 = ‖f.toLp‖` for every `s : ℝ`.
* `Papers.arxiv_2410_15211.circleDualEquivInt`,
  `Papers.arxiv_2410_15211.circleDualEquivInt_iff`,
  `Papers.arxiv_2410_15211.infinite_unitaryDual_circle`: explicit bijection
  `UnitaryDual (Multiplicative (AddCircle (1 : ℝ))) ≃ ℤ` and infiniteness of the circle unitary
  dual.
* `Papers.arxiv_2410_15211.erratum_sobolev_not_continuous_embedding_non_hilbert`,
  `Papers.arxiv_2410_15211.erratum_sobolev_not_complete_non_hilbert`: on
  `G = Multiplicative (AddCircle (1 : ℝ))`, `A = lp (fun _ : ℕ ↦ ℂ) 1`, and `γ = 0`, explicit
  proofs that `SobolevSpace G A γ s` is neither continuously embedded in `Lp A 2 (haarProb G)`
  nor complete for any `s : ℝ`.
* `Papers.arxiv_2410_15211.nonvacuous_sobolev_nonabelian_perm3`,
  `Papers.arxiv_2410_15211.nonvacuous_sobolev_infinite_circle`: joint intended-domain
  non-vacuity witnesses for `UnitaryDual`, `AssiamouaSpace`, `TensorAssiamouaSpace`,
  `vectorPlancherelEquiv`, `tensorPlancherelEquiv`, `SobolevSpace`, `completeSpace_sobolevSpace`,
  `sobolevToLpCLM`, and `sobolevToContinuousMapCLM` on non-abelian $S_3$ and infinite connected
  $S^1$.

## Source correspondence

* Section 7, Theorem 7.1(1)–(2) (`arXiv:2410.15211v1`, lines 237–241): sharpness of the Hilbert
  hypothesis on `A` established by `erratum_sobolev_norm_le_non_hilbert_counterexample`,
  `erratum_sobolev_not_continuous_embedding_non_hilbert`, and
  `erratum_sobolev_not_complete_non_hilbert`.
* Joint intended-domain satisfaction of Sections 2, 4, 5, and 7:
  `nonvacuous_sobolev_nonabelian_perm3` and `nonvacuous_sobolev_infinite_circle`.

## Formalization Notes

* Section 7, Theorem 7.1(1)–(2) (`arXiv:2410.15211v1`, lines 237–241): the theorem asserts for any
  complex Banach space `A` that $H_\gamma^s(G, A)$ is complete and continuously embeds into
  $L^2(G, A)$ with $\|f\|_{L^2(G, A)} \le \|f\|_{H_\gamma^s(G, A)}$. Both the norm inequality
  (already on $G = \mathbb{Z}/2\mathbb{Z}$, $A = \ell^1_2$) and the boundedness and completeness
  statements (on $G = S^1$, $A = \ell^1(\mathbb{N}, \mathbb{C})$) fail when `A` is not Hilbert.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_15211

/-! ### Shared $L^2$ and `SobolevSpace` norm helpers -/

section Helpers

private lemma norm_lp_two_of_ae_norm_eq {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup B] (f : Lp B 2 (TauCeti.haarProb G)) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ᵐ x ∂TauCeti.haarProb G, ‖(f : G → B) x‖ = c) : ‖f‖ = c := by
  have henr : ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal (c ^ 2) := by
    have heq : ‖f‖ = (eLpNorm (f : G → B) 2 (TauCeti.haarProb G)).toReal := Lp.norm_def f
    rw [heq, ← ENNReal.toReal_pow,
      ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hae : (fun x : G ↦ ‖(f : G → B) x‖ₑ ^ (2 : ℝ)) =ᵐ[TauCeti.haarProb G]
        fun _ : G ↦ ENNReal.ofReal (c ^ 2) := by
      filter_upwards [hnorm] with x hx
      rw [ENNReal.rpow_two, ← ofReal_norm, hx, ENNReal.ofReal_pow hc]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hc).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp henr)

private lemma integrable_inner_adjoint_smul_ex {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {f : G → B}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    Integrable (fun x : G ↦ ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • f x) (TauCeti.haarProb G) :=
  integrable_inner_adjoint_smul hf σ ξ η

private lemma vectorFourier_clm_comp {G B C : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
    (π : B →L[ℂ] C) {f : G → B} (hf : Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    π (vectorFourier f σ ξ η) = vectorFourier (fun x ↦ π (f x)) σ ξ η := by
  have hint_pi : Integrable (fun x : G ↦ π (f x)) (TauCeti.haarProb G) := π.integrable_comp hf
  rw [vectorFourier_apply hf, vectorFourier_apply hint_pi,
    ← π.integral_comp_comm (integrable_inner_adjoint_smul_ex hf σ ξ η)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [map_smul])

private lemma sum_fin_repDim_comm {G B : Type*} [CommGroup G] [TopologicalSpace G] [AddCommMonoid B]
    (σ : UnitaryDual G) (F : Fin (repDimNat σ) → Fin (repDimNat σ) → B) :
    ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ), F i j =
      F ⟨0, repDimNat_pos σ⟩ ⟨0, repDimNat_pos σ⟩ := by
  let i₀ : Fin (repDimNat σ) := ⟨0, repDimNat_pos σ⟩
  have huniq : ∀ j : Fin (repDimNat σ), j = i₀ := fun j ↦ Fin.ext (by
    have := repDimNat_eq_one_of_commGroup σ; omega)
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun hi ↦ absurd (Finset.mem_univ _) hi),
    Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]

end Helpers

/-! ### Erratum counterexample for the $L^2$ norm bound on $\mathbb{Z}/2\mathbb{Z}$ -/

section NormLeCounterexample

/-- On any finite discrete commutative group `G` of cardinality `2`, `A = PiLp 1 (fun _ : Fin 2 ↦
ℂ)`, `γ = 0`, and any `s : ℝ`, the norm inequality `‖f.toLp‖ ≤ ‖f‖` fails. -/
theorem erratum_sobolev_norm_le_non_hilbert_of_card_two {G : Type*} [CommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hcard : Nat.card G = 2) (s : ℝ) :
    ∃ f : SobolevSpace G (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) (fun _ ↦ 0) s,
      ‖f‖ = Real.sqrt 2 ∧ ‖f.toLp‖ = 2 ∧ ‖f‖ < ‖f.toLp‖ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Finite (UnitaryDual G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (UnitaryDual G) := Fintype.ofFinite _
  let A := PiLp 1 (fun _ : Fin 2 ↦ ℂ)
  obtain ⟨g₁, hg₁_ne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hcard]; decide) (1 : G)
  have huniv : (Finset.univ : Finset G) = {1, g₁} :=
    (Finset.eq_univ_of_card ({1, g₁} : Finset G)
      (by rw [Finset.card_pair hg₁_ne.symm, ← Nat.card_eq_fintype_card, hcard])).symm
  have hg₁_sq : g₁ * g₁ = 1 := by
    have hmem : g₁ * g₁ ∈ ({1, g₁} : Finset G) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact h1
    · rw [Finset.mem_singleton] at h2
      exact absurd (mul_eq_right.mp h2) hg₁_ne
  have hg₁_inv : g₁⁻¹ = g₁ := inv_eq_of_mul_eq_one_right hg₁_sq
  let ePlus : A := WithLp.toLp 1 ![1, 1]
  let eMinus : A := WithLp.toLp 1 ![1, -1]
  let fFun : G → A := fun x ↦ if x = 1 then ePlus else eMinus
  let fC : C(G, A) := ⟨fFun, continuous_of_discreteTopology⟩
  let fLp : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) fC
  have hfLp_coe : (fLp : G → A) = fFun :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) fC)
  have hf_mem : MemSobolev (G := G) (A := A) (fun _ ↦ 0) s fLp := by
    rw [memSobolev_iff, memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    exact Summable.of_finite
  let f : SobolevSpace G A (fun _ ↦ 0) s := ⟨fLp, hf_mem⟩
  have hf_toLp_norm : ‖f.toLp‖ = 2 := by
    refine norm_lp_two_of_ae_norm_eq f.toLp zero_le_two (Eventually.of_forall fun x ↦ ?_)
    change ‖(fLp : G → A) x‖ = 2
    rw [hfLp_coe]
    dsimp only [fFun]
    split_ifs
    · rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [ePlus]
    · rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [eMinus]
  let π0 : A →L[ℂ] ℂ := PiLp.proj 1 (fun _ : Fin 2 ↦ ℂ) 0
  let π1 : A →L[ℂ] ℂ := PiLp.proj 1 (fun _ : Fin 2 ↦ ℂ) 1
  have hπ0_plus : π0 ePlus = 1 := by rw [PiLp.proj_apply]; simp [ePlus]
  have hπ0_minus : π0 eMinus = 1 := by rw [PiLp.proj_apply]; simp [eMinus]
  have hπ1_plus : π1 ePlus = 1 := by rw [PiLp.proj_apply]; simp [ePlus]
  have hπ1_minus : π1 eMinus = -1 := by rw [PiLp.proj_apply]; simp [eMinus]
  let f0C : C(G, ℂ) := ⟨fun x ↦ π0 (fFun x), continuous_of_discreteTopology⟩
  let f1C : C(G, ℂ) := ⟨fun x ↦ π1 (fFun x), continuous_of_discreteTopology⟩
  let f0 : Lp ℂ 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) f0C
  let f1 : Lp ℂ 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) f1C
  have hf0_coe : (f0 : G → ℂ) = fun x ↦ π0 (fFun x) :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) f0C)
  have hf1_coe : (f1 : G → ℂ) = fun x ↦ π1 (fFun x) :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) f1C)
  have hf0_norm : ‖f0‖ = 1 := by
    refine norm_lp_two_of_ae_norm_eq f0 zero_le_one (Eventually.of_forall fun x ↦ ?_)
    rw [hf0_coe]; dsimp only [fFun]; split_ifs
    · rw [hπ0_plus, norm_one]
    · rw [hπ0_minus, norm_one]
  have hf1_norm : ‖f1‖ = 1 := by
    refine norm_lp_two_of_ae_norm_eq f1 zero_le_one (Eventually.of_forall fun x ↦ ?_)
    rw [hf1_coe]; dsimp only [fFun]; split_ifs
    · rw [hπ1_plus, norm_one]
    · rw [hπ1_minus, norm_neg, norm_one]
  let i₀ : ∀ σ : UnitaryDual G, Fin (repDimNat σ) := fun σ ↦ ⟨0, repDimNat_pos σ⟩
  let a : UnitaryDual G → ℂ := fun σ ↦
    vectorFourier (f0 : G → ℂ) σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))
  let b : UnitaryDual G → ℂ := fun σ ↦
    vectorFourier (f1 : G → ℂ) σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))
  have ha_sum : (∑ σ : UnitaryDual G, ‖a σ‖ ^ 2) = 1 := by
    have hsq := norm_sq_assiamoua_two_vectorFourier f0
    have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := ℂ) (p := 2) ENNReal.ofNat_ne_top
      ⟨vectorFourier (f0 : G → ℂ), memAssiamoua_two_vectorFourier f0⟩
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hr
    rw [hr, tsum_fintype] at hsq
    rw [hf0_norm, one_pow] at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdim1 : (repDimNat σ : ℝ) = 1 := by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one]
    have huniq : ∀ k : Fin (repDimNat σ), k = i₀ σ := fun k ↦ Fin.ext (by
      have := repDimNat_eq_one_of_commGroup σ; omega)
    rw [Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ _) hi),
      Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ _) hi),
      hdim1, one_mul]
  have hb_sum : (∑ σ : UnitaryDual G, ‖b σ‖ ^ 2) = 1 := by
    have hsq := norm_sq_assiamoua_two_vectorFourier f1
    have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := ℂ) (p := 2) ENNReal.ofNat_ne_top
      ⟨vectorFourier (f1 : G → ℂ), memAssiamoua_two_vectorFourier f1⟩
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hr
    rw [hr, tsum_fintype] at hsq
    rw [hf1_norm, one_pow] at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdim1 : (repDimNat σ : ℝ) = 1 := by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one]
    have huniq : ∀ k : Fin (repDimNat σ), k = i₀ σ := fun k ↦ Fin.ext (by
      have := repDimNat_eq_one_of_commGroup σ; omega)
    rw [Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ _) hi),
      Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ _) hi),
      hdim1, one_mul]
  have hcomp_eq : ∀ (σ : UnitaryDual G),
      π0 (vectorFourier (f.toLp : G → A) σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))) = a σ ∧
        π1 (vectorFourier (f.toLp : G → A) σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))) = b σ := by
    intro σ
    constructor
    · rw [vectorFourier_clm_comp π0 ((Lp.memLp f.toLp).integrable one_le_two)]
      refine congrArg (fun g : G → ℂ ↦
        vectorFourier g σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))) (funext fun x ↦ ?_)
      change π0 ((fLp : G → A) x) = (f0 : G → ℂ) x
      rw [hfLp_coe, hf0_coe]
    · rw [vectorFourier_clm_comp π1 ((Lp.memLp f.toLp).integrable one_le_two)]
      refine congrArg (fun g : G → ℂ ↦
        vectorFourier g σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))) (funext fun x ↦ ?_)
      change π1 ((fLp : G → A) x) = (f1 : G → ℂ) x
      rw [hfLp_coe, hf1_coe]
  have hdisj : ∀ σ : UnitaryDual G, a σ = 0 ∨ b σ = 0 := by
    intro σ
    let e₀ := repBasis σ (i₀ σ)
    have hdim1 := repDimNat_eq_one_of_commGroup σ
    have huniq : ∀ k : Fin (repDimNat σ), k = i₀ σ := fun k ↦ Fin.ext (by omega)
    have hv : ∀ v : repSpace σ, v = ⟪e₀, v⟫_ℂ • e₀ := fun v ↦ by
      conv_lhs => rw [← (repBasis σ).sum_repr' v, Finset.sum_eq_single (i₀ σ)
        (fun j _ hj ↦ absurd (huniq j) hj) (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    let lam : ℂ := ⟪e₀, repHom σ g₁ e₀⟫_ℂ
    have hlam_act : repHom σ g₁ e₀ = lam • e₀ := hv (repHom σ g₁ e₀)
    have hlam_sq : lam ^ 2 = 1 := by
      have he1 : repHom σ g₁ (repHom σ g₁ e₀) = e₀ := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          hg₁_sq, map_one, one_apply_eq_self]
      rw [hlam_act, map_smul, hlam_act, smul_smul, ← sq] at he1
      have hinner := congrArg (fun w : repSpace σ ↦ ⟪e₀, w⟫_ℂ) he1
      rw [inner_smul_right, OrthonormalBasis.inner_eq_one (repBasis σ) (i₀ σ), mul_one] at hinner
      exact hinner
    have hadj_g1 : ⟪e₀, (repHom σ g₁).adjoint e₀⟫_ℂ = lam := by
      rw [(isUnitary_repHom σ).adjoint_eq_inv, hg₁_inv]
    have hadj_1 : ⟪e₀, (repHom σ 1).adjoint e₀⟫_ℂ = 1 := by
      rw [(isUnitary_repHom σ).adjoint_eq_inv, inv_one, map_one, one_apply_eq_self,
        OrthonormalBasis.inner_eq_one (repBasis σ) (i₀ σ)]
    have ha_val : a σ = (Nat.card G : ℂ)⁻¹ * (1 + lam) := by
      dsimp only [a]
      rw [vectorFourier_basis, TauCeti.integral_haarProb_eq_inv_mul_sum, huniv,
        Finset.sum_pair hg₁_ne.symm, hf0_coe]
      simp only [fFun, ↓reduceIte, hg₁_ne, hπ0_plus, hπ0_minus, e₀, hadj_1, hadj_g1,
        smul_eq_mul, mul_one]
    have hb_val : b σ = (Nat.card G : ℂ)⁻¹ * (1 - lam) := by
      dsimp only [b]
      rw [vectorFourier_basis, TauCeti.integral_haarProb_eq_inv_mul_sum, huniv,
        Finset.sum_pair hg₁_ne.symm, hf1_coe]
      simp only [fFun, ↓reduceIte, hg₁_ne, hπ1_plus, hπ1_minus, e₀, hadj_1, hadj_g1,
        smul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
    rcases sq_eq_one_iff.mp hlam_sq with hlam1 | hlam1
    · right; rw [hb_val, hlam1, sub_self, mul_zero]
    · left; rw [ha_val, hlam1]; simp
  have hf_norm_sq : ‖f‖ ^ 2 = 2 := by
    rw [norm_sq_sobolevSpace_eq f, tsum_fintype]
    have hterm : ∀ σ : UnitaryDual G,
        (repDimNat σ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖vectorFourier (f.toLp : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2 =
          ‖a σ‖ ^ 2 + ‖b σ‖ ^ 2 := fun σ ↦ by
      have hdim1 : (repDimNat σ : ℝ) = 1 := by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one]
      have huniq : ∀ k : Fin (repDimNat σ), k = i₀ σ := fun k ↦ Fin.ext (by
        have := repDimNat_eq_one_of_commGroup σ; omega)
      rw [Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
          (fun hi ↦ absurd (Finset.mem_univ _) hi),
        Finset.sum_eq_single (i₀ σ) (fun j _ hj ↦ absurd (huniq j) hj)
          (fun hi ↦ absurd (Finset.mem_univ _) hi),
        hdim1, sq (0 : ℝ), mul_zero, add_zero, Real.one_rpow, one_mul, one_mul]
      have hpi : ‖vectorFourier (f.toLp : G → A) σ (repBasis σ (i₀ σ)) (repBasis σ (i₀ σ))‖ =
          ‖a σ‖ + ‖b σ‖ := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        change ‖π0 (vectorFourier (f.toLp : G → A) σ (repBasis σ (i₀ σ))
            (repBasis σ (i₀ σ)))‖ +
          ‖π1 (vectorFourier (f.toLp : G → A) σ (repBasis σ (i₀ σ))
            (repBasis σ (i₀ σ)))‖ = _
        rw [(hcomp_eq σ).1, (hcomp_eq σ).2]
      rw [hpi]
      rcases hdisj σ with ha0 | hb0
      · simp [ha0]
      · simp [hb0]
    simp_rw [hterm, Finset.sum_add_distrib, ha_sum, hb_sum]
    norm_num
  have hf_norm : ‖f‖ = Real.sqrt 2 := by
    rw [← hf_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hlt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨f, hf_norm, hf_toLp_norm, by rw [hf_norm, hf_toLp_norm]; exact hlt⟩

/-- Concrete counterexample on `G = Multiplicative (ZMod 2)` (with the discrete topology),
`A = PiLp 1 (fun _ : Fin 2 ↦ ℂ)`, and `γ = 0` showing that `‖f‖ = Real.sqrt 2 < 2 = ‖f.toLp‖`
in `SobolevSpace G A γ s` for every `s : ℝ`. -/
theorem erratum_sobolev_norm_le_non_hilbert_counterexample (s : ℝ) :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ∃ f : SobolevSpace (Multiplicative (ZMod 2)) (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) (fun _ ↦ 0) s,
      ‖f‖ = Real.sqrt 2 ∧ ‖f.toLp‖ = 2 ∧ ‖f‖ < ‖f.toLp‖ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
  let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact erratum_sobolev_norm_le_non_hilbert_of_card_two (G := Multiplicative (ZMod 2)) (by simp) s

end NormLeCounterexample

/-! ### Unitary dual classification of the circle group -/

section CircleUnitaryDual

private noncomputable def circleDualToInt
    (σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) : ℤ :=
  (ContRepresentation.existsUnique_nonempty_equiv_fourierRep
    (repHom σ) (continuous_repHom σ) (isIrreducible_repHom σ)).exists.choose

private noncomputable def intToCircleDual (n : ℤ) :
    UnitaryDual (Multiplicative (AddCircle (1 : ℝ))) :=
  (existsUnique_unitaryDual_of_isTopologicallyIrreducible
    (G := Multiplicative (AddCircle (1 : ℝ))) (H := ℂ) (τ := TauCeti.fourierRep 1 n)
    ((isStronglyContinuousUnitary_iff _).mpr ⟨TauCeti.isUnitary_fourierRep 1 n,
      fun _ ↦ (TauCeti.continuous_fourierRep 1 n).clm_apply continuous_const⟩)
    (isTopologicallyIrreducible_of_isIrreducible
      (TauCeti.isIrreducible_fourierRep 1 n))).exists.choose

private lemma circleDualToInt_spec
    (σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :
    Nonempty ((repHom σ).Equiv (TauCeti.fourierRep 1 (circleDualToInt σ))) :=
  (ContRepresentation.existsUnique_nonempty_equiv_fourierRep
    (repHom σ) (continuous_repHom σ) (isIrreducible_repHom σ)).exists.choose_spec

private lemma intToCircleDual_spec (n : ℤ) :
    AreUnitarilyEquivalent (TauCeti.fourierRep 1 n) (repHom (intToCircleDual n)) :=
  (existsUnique_unitaryDual_of_isTopologicallyIrreducible
    (G := Multiplicative (AddCircle (1 : ℝ))) (H := ℂ) (τ := TauCeti.fourierRep 1 n)
    ((isStronglyContinuousUnitary_iff _).mpr ⟨TauCeti.isUnitary_fourierRep 1 n,
      fun _ ↦ (TauCeti.continuous_fourierRep 1 n).clm_apply continuous_const⟩)
    (isTopologicallyIrreducible_of_isIrreducible
      (TauCeti.isIrreducible_fourierRep 1 n))).exists.choose_spec

/-- Canonical bijection between `UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))` and `ℤ`
matching `repHom σ` with `TauCeti.fourierRep 1 n`. -/
noncomputable def circleDualEquivInt :
    UnitaryDual (Multiplicative (AddCircle (1 : ℝ))) ≃ ℤ where
  toFun := circleDualToInt
  invFun := intToCircleDual
  left_inv σ := by
    obtain ⟨φ⟩ := circleDualToInt_spec σ
    obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq
      (isUnitary_repHom σ) (TauCeti.isUnitary_fourierRep 1 (circleDualToInt σ))
      (isIrreducible_repHom σ) φ
    have heq : AreUnitarilyEquivalent (TauCeti.fourierRep 1 (circleDualToInt σ)) (repHom σ) :=
      ((areUnitarilyEquivalent_iff_exists_congr_eq (repHom σ)
        (TauCeti.fourierRep 1 (circleDualToInt σ))).mpr ⟨e, he⟩).symm
    exact (existsUnique_unitaryDual_of_isTopologicallyIrreducible
      (G := Multiplicative (AddCircle (1 : ℝ))) (H := ℂ)
      (τ := TauCeti.fourierRep 1 (circleDualToInt σ))
      ((isStronglyContinuousUnitary_iff _).mpr
        ⟨TauCeti.isUnitary_fourierRep 1 (circleDualToInt σ), fun _ ↦
          (TauCeti.continuous_fourierRep 1 (circleDualToInt σ)).clm_apply continuous_const⟩)
      (isTopologicallyIrreducible_of_isIrreducible
        (TauCeti.isIrreducible_fourierRep 1 (circleDualToInt σ)))).unique
      (intToCircleDual_spec (circleDualToInt σ)) heq
  right_inv n := by
    obtain ⟨S, hS⟩ := (areUnitarilyEquivalent_iff_exists_congr_eq
      (TauCeti.fourierRep 1 n) (repHom (intToCircleDual n))).mp (intToCircleDual_spec n)
    have hnon : Nonempty ((repHom (intToCircleDual n)).Equiv (TauCeti.fourierRep 1 n)) :=
      ⟨hS ▸ ((TauCeti.fourierRep 1 n).congrEquiv S.toContinuousLinearEquiv).symm⟩
    exact ((ContRepresentation.existsUnique_nonempty_equiv_fourierRep
      (repHom (intToCircleDual n)) (continuous_repHom (intToCircleDual n))
      (isIrreducible_repHom (intToCircleDual n))).unique
      (circleDualToInt_spec (intToCircleDual n)) hnon)

/-- Characterization of `circleDualEquivInt σ = n` via continuous representation equivalence with
`TauCeti.fourierRep 1 n`. -/
@[simp]
theorem circleDualEquivInt_iff (σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) (n : ℤ) :
    circleDualEquivInt σ = n ↔ Nonempty ((repHom σ).Equiv (TauCeti.fourierRep 1 n)) := by
  constructor
  · intro h; rw [← h]; exact circleDualToInt_spec σ
  · intro hn
    exact (ContRepresentation.existsUnique_nonempty_equiv_fourierRep
      (repHom σ) (continuous_repHom σ) (isIrreducible_repHom σ)).unique
      (circleDualToInt_spec σ) hn

/-- `circleDualEquivInt.symm n` represents `TauCeti.fourierRep 1 n` up to unitary equivalence. -/
theorem areUnitarilyEquivalent_circleDualEquivInt_symm (n : ℤ) :
    AreUnitarilyEquivalent (TauCeti.fourierRep 1 n) (repHom (circleDualEquivInt.symm n)) :=
  intToCircleDual_spec n

/-- The unitary dual of `Multiplicative (AddCircle (1 : ℝ))` is infinite. -/
theorem infinite_unitaryDual_circle :
    Infinite (UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :=
  Equiv.infinite_iff circleDualEquivInt |>.mpr Int.infinite

private lemma repHom_circleDualEquivInt_symm_basis (n : ℤ)
    (x : Multiplicative (AddCircle (1 : ℝ))) :
    let σ := circleDualEquivInt.symm n
    let e₀ := repBasis σ ⟨0, repDimNat_pos σ⟩
    repHom σ x e₀ = (fourier n (Multiplicative.toAdd x) : ℂ) • e₀ ∧
      ⟪e₀, repHom σ x e₀⟫_ℂ = (fourier n (Multiplicative.toAdd x) : ℂ) := by
  intro σ e₀
  obtain ⟨S, hS⟩ := (areUnitarilyEquivalent_iff_forall_apply (TauCeti.fourierRep 1 n)
    (repHom σ)).mp (areUnitarilyEquivalent_circleDualEquivInt_symm n)
  let v : repSpace σ := S (1 : ℂ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hdim1 : repDimNat σ = 1 := repDimNat_eq_one_of_commGroup σ
  let i₀ : Fin (repDimNat σ) := ⟨0, repDimNat_pos σ⟩
  have huniq : ∀ k : Fin (repDimNat σ), k = i₀ := fun k ↦ Fin.ext (by omega)
  have hv_eq : v = ⟪e₀, v⟫_ℂ • e₀ := by
    conv_lhs => rw [← (repBasis σ).sum_repr' v, Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (huniq j) hj) (fun hi ↦ absurd (Finset.mem_univ _) hi)]
  let c : ℂ := ⟪e₀, v⟫_ℂ
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hv0 : v = 0 := by
      rw [hv_eq]
      change c • e₀ = 0
      rw [hc0, zero_smul]
    rw [hv0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hv_act : repHom σ x v = (fourier n (Multiplicative.toAdd x) : ℂ) • v := by
    have hact : repHom σ x v = S (TauCeti.fourierRep 1 n x (1 : ℂ)) := hS x (1 : ℂ)
    rw [TauCeti.fourierRep_apply, mul_one] at hact
    calc repHom σ x v = S ((fourier n (Multiplicative.toAdd x) : ℂ) • (1 : ℂ)) := by
          simpa only [smul_eq_mul, mul_one] using hact
      _ = (fourier n (Multiplicative.toAdd x) : ℂ) • v := map_smul S _ (1 : ℂ)
  have hact_e₀ : repHom σ x e₀ = (fourier n (Multiplicative.toAdd x) : ℂ) • e₀ := by
    have hmul : c • repHom σ x e₀ =
        c • ((fourier n (Multiplicative.toAdd x) : ℂ) • e₀) := by
      calc c • repHom σ x e₀ = repHom σ x (c • e₀) := (map_smul _ c e₀).symm
        _ = repHom σ x v := by rw [← hv_eq]
        _ = (fourier n (Multiplicative.toAdd x) : ℂ) • (c • e₀) := by rw [hv_act, ← hv_eq]
        _ = c • ((fourier n (Multiplicative.toAdd x) : ℂ) • e₀) := smul_comm _ c _
    exact smul_right_injective (repSpace σ) hc_ne hmul
  refine ⟨hact_e₀, ?_⟩
  rw [hact_e₀, inner_smul_right, OrthonormalBasis.inner_eq_one (repBasis σ) i₀, mul_one]

end CircleUnitaryDual

/-! ### Circle + $\ell^1(\mathbb{N}, \mathbb{C})$ counterexamples to Theorem 7.1(1)–(2) -/

section CircleEllOneCounterexamples

private noncomputable def circleEll1Coeff (σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :
    SesqMap (repSpace σ) (lp (fun _ : ℕ ↦ ℂ) 1) :=
  let k := (circleDualEquivInt σ).toNat
  if (circleDualEquivInt σ) = (k : ℤ) then
    sesqMapOfMatrix σ fun _ _ ↦ (((k + 1 : ℝ)⁻¹ : ℂ) • lp.single (1 : ℝ≥0∞) k (1 : ℂ))
  else 0

private lemma circleEll1Coeff_κ (k : ℕ) :
    circleEll1Coeff (circleDualEquivInt.symm (k : ℤ)) =
      sesqMapOfMatrix (circleDualEquivInt.symm (k : ℤ))
        fun _ _ ↦ (((k + 1 : ℝ)⁻¹ : ℂ) • lp.single (1 : ℝ≥0∞) k (1 : ℂ)) := by
  dsimp only [circleEll1Coeff]
  simp

private lemma circleEll1Coeff_of_not_nat {σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))}
    (h : ∀ k : ℕ, σ ≠ circleDualEquivInt.symm (k : ℤ)) : circleEll1Coeff σ = 0 := by
  dsimp only [circleEll1Coeff]
  rw [ite_eq_right]
  intro hnat
  exact h (circleDualEquivInt σ).toNat (circleDualEquivInt.injective (by simpa using hnat))

private noncomputable def circleHarmonicC (N : ℕ) :
    C(Multiplicative (AddCircle (1 : ℝ)), lp (fun _ : ℕ ↦ ℂ) 1) := by
  classical
  exact vectorFourierSynthesis
    ((Finset.range N).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ)))
    circleEll1Coeff

private lemma circleHarmonicC_apply (N : ℕ) (x : Multiplicative (AddCircle (1 : ℝ))) :
    circleHarmonicC N x = ∑ k ∈ Finset.range N,
      lp.single (1 : ℝ≥0∞) k
        ((fourier (k : ℤ) (Multiplicative.toAdd x) : ℂ) * ((k + 1 : ℝ)⁻¹ : ℂ)) := by
  classical
  rw [circleHarmonicC, vectorFourierSynthesis_apply,
    Finset.sum_image (fun a _ b _ hab ↦ by exact_mod_cast circleDualEquivInt.symm.injective hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let σ := circleDualEquivInt.symm (k : ℤ)
  rw [sum_fin_repDim_comm σ,
    show (repDimNat σ : ℂ) = 1 by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one], one_smul,
    circleEll1Coeff_κ, sesqMapOfMatrix_basis, (repHom_circleDualEquivInt_symm_basis k x).2,
    smul_smul, ← lp.single_smul]
  simp only [smul_eq_mul, mul_one]

private lemma norm_circleHarmonicC_apply (N : ℕ) (x : Multiplicative (AddCircle (1 : ℝ))) :
    ‖circleHarmonicC N x‖ = ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹ := by
  rw [circleHarmonicC_apply]
  have hrpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := (1 : ℝ≥0∞)) (by norm_num)
    (fun k ↦ (fourier (k : ℤ) (Multiplicative.toAdd x) : ℂ) * ((k + 1 : ℝ)⁻¹ : ℂ))
    (Finset.range N)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hrpow
  rw [hrpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private noncomputable def circleHarmonicSeq (s : ℝ) (N : ℕ) :
    SobolevSpace (Multiplicative (AddCircle (1 : ℝ))) (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s :=
  ⟨continuousMapToLpCLM (2 : ℝ≥0∞) (circleHarmonicC N), by
    classical
    rw [memSobolev_iff, memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    refine summable_of_ne_finset_zero
      (s := (Finset.range N).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ))) fun τ hτ ↦ ?_
    have hae : (continuousMapToLpCLM (2 : ℝ≥0∞) (circleHarmonicC N) :
        Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) =ᵐ[TauCeti.haarProb _]
        (circleHarmonicC N : _) :=
      coeFn_continuousMapToLpCLM 2 (circleHarmonicC N)
    rw [sobolevWeightedFourier_congr_ae (fun _ ↦ 0) s hae, sobolevWeightedFourier_apply,
      circleHarmonicC, vectorFourier_vectorFourierSynthesis (Classical.decEq _),
      ite_eq_right hτ, smul_zero]
    simp⟩

private lemma vectorFourier_circleHarmonicSeq (s : ℝ) (N : ℕ)
    (τ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :
    let _ : DecidableEq (UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) := Classical.decEq _
    vectorFourier ((circleHarmonicSeq s N).toLp :
      Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) τ =
      if τ ∈ (Finset.range N).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ))
      then circleEll1Coeff τ else 0 := by
  classical
  have hae := coeFn_continuousMapToLpCLM (G := Multiplicative (AddCircle (1 : ℝ)))
    (A := lp (fun _ : ℕ ↦ ℂ) 1) 2 (circleHarmonicC N)
  change vectorFourier ((continuousMapToLpCLM 2 (circleHarmonicC N) :
    Multiplicative (AddCircle (1 : ℝ)) → _)) τ = _
  rw [vectorFourier_congr_ae hae τ, circleHarmonicC, vectorFourier_vectorFourierSynthesis _]

private lemma norm_circleHarmonicSeq_toLp (s : ℝ) (N : ℕ) :
    ‖(circleHarmonicSeq s N).toLp‖ = ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹ := by
  refine norm_lp_two_of_ae_norm_eq (circleHarmonicSeq s N).toLp
    (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
  filter_upwards [coeFn_continuousMapToLpCLM (G := Multiplicative (AddCircle (1 : ℝ)))
    (A := lp (fun _ : ℕ ↦ ℂ) 1) 2 (circleHarmonicC N)] with x hx
  change ‖(continuousMapToLpCLM 2 (circleHarmonicC N) :
    Multiplicative (AddCircle (1 : ℝ)) → _) x‖ = _
  rw [hx, norm_circleHarmonicC_apply]

private lemma summable_inv_succ_sq : Summable fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) ^ 2 := by
  have h2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr h2
  refine hshift.congr fun k ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, inv_pow]

private lemma norm_sq_sobolev_circleEll1_finset (s : ℝ) (I : Finset ℕ)
    (f : SobolevSpace (Multiplicative (AddCircle (1 : ℝ)))
      (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s)
    (hfour : let _ : DecidableEq (UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :=
        Classical.decEq _
      ∀ σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ))),
        vectorFourier (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) σ =
          if σ ∈ I.image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ))
          then circleEll1Coeff σ else 0) :
    ‖f‖ ^ 2 = ∑ k ∈ I, ((k + 1 : ℝ)⁻¹) ^ 2 := by
  classical
  rw [norm_sq_sobolevSpace_eq]
  let S : Finset (UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :=
    I.image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ))
  have hts :
      (∑' σ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ))),
        (repDimNat σ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖vectorFourier (f.toLp :
              Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
              σ (repBasis σ j) (repBasis σ i)‖ ^ 2) =
        ∑ σ ∈ S, (repDimNat σ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖vectorFourier (f.toLp :
              Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
              σ (repBasis σ j) (repBasis σ i)‖ ^ 2 := by
    refine tsum_eq_sum fun σ hσ ↦ ?_
    rw [hfour σ, ite_eq_right hσ]
    simp
  rw [hts, Finset.sum_image
    (fun a _ b _ hab ↦ by exact_mod_cast circleDualEquivInt.symm.injective hab)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  let σ := circleDualEquivInt.symm (k : ℤ)
  have hmem : σ ∈ S := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hdim1 : (repDimNat σ : ℝ) = 1 := by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one]
  rw [sum_fin_repDim_comm σ, hdim1, sq (0 : ℝ), mul_zero, add_zero, Real.one_rpow, one_mul,
    one_mul, hfour σ, ite_eq_left hmem, circleEll1Coeff_κ, sesqMapOfMatrix_basis, norm_smul,
    lp.norm_single (by norm_num), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_one, mul_one]

private lemma norm_sq_circleHarmonicSeq (s : ℝ) (N : ℕ) :
    ‖circleHarmonicSeq s N‖ ^ 2 = ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹) ^ 2 :=
  norm_sq_sobolev_circleEll1_finset s (Finset.range N) (circleHarmonicSeq s N)
    (vectorFourier_circleHarmonicSeq s N)

/-- On `G = Multiplicative (AddCircle (1 : ℝ))`, `A = lp (fun _ : ℕ ↦ ℂ) 1`, and `γ = 0`,
`SobolevSpace G A γ s` does NOT continuously embed into `Lp A 2 (TauCeti.haarProb G)` for any
`s : ℝ`. -/
theorem erratum_sobolev_not_continuous_embedding_non_hilbert (s : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : SobolevSpace (Multiplicative (AddCircle (1 : ℝ)))
      (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s, ‖f.toLp‖ ≤ C * ‖f‖ := by
  rintro ⟨C, hC⟩
  let B : ℝ := (∑' k : ℕ, ((k + 1 : ℝ)⁻¹) ^ 2) ^ (1 / 2 : ℝ)
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _
  have hle_B : ∀ N : ℕ, ‖circleHarmonicSeq s N‖ ≤ B := fun N ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero hB_nonneg ?_
    rw [norm_sq_circleHarmonicSeq, ← Real.rpow_natCast, ← Real.rpow_mul
      (tsum_nonneg fun _ ↦ sq_nonneg _), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact summable_inv_succ_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hbdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹ ≤ max C 0 * B := fun N ↦ by
    calc ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹ = ‖(circleHarmonicSeq s N).toLp‖ :=
          (norm_circleHarmonicSeq_toLp s N).symm
      _ ≤ C * ‖circleHarmonicSeq s N‖ := hC (circleHarmonicSeq s N)
      _ ≤ max C 0 * ‖circleHarmonicSeq s N‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
      _ ≤ max C 0 * B := mul_le_mul_of_nonneg_left (hle_B N) (le_max_right C 0)
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹) atTop atTop := by
    simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (max C 0 * B)).exists
  linarith [hbdd N]

private lemma norm_sobolev_zeroWeight_basis_le {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (s : ℝ) (f : SobolevSpace G A (fun _ ↦ 0) s) (τ : UnitaryDual G)
    (j i : Fin (repDimNat τ)) :
    ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j) (repBasis τ i)‖ ≤ ‖f‖ := by
  have hsum := (memSobolev_iff_summable (fun _ : UnitaryDual G ↦ (0 : ℝ)) s f.toLp).mp
    f.memSobolev
  have hle_tsum : (repDimNat τ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
      ∑ i' : Fin (repDimNat τ), ∑ j' : Fin (repDimNat τ),
        ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i')‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_sobolevSpace_eq]
    exact hsum.le_tsum τ fun σ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by norm_num) _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm_inner : ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j) (repBasis τ i)‖ ^ 2 ≤
      ∑ j' : Fin (repDimNat τ),
        ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' : Fin (repDimNat τ) ↦
        ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hterm_le : ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j) (repBasis τ i)‖ ^ 2 ≤
      ∑ i' : Fin (repDimNat τ), ∑ j' : Fin (repDimNat τ),
        ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i')‖ ^ 2 :=
    hterm_inner.trans (Finset.single_le_sum
      (f := fun i' : Fin (repDimNat τ) ↦ ∑ j' : Fin (repDimNat τ),
        ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i')‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hdim_ge : (1 : ℝ) ≤ (repDimNat τ : ℝ) := by exact_mod_cast repDimNat_pos τ
  have hsq : ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j) (repBasis τ i)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    calc ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j) (repBasis τ i)‖ ^ 2
        ≤ 1 * 1 * ∑ i' : Fin (repDimNat τ), ∑ j' : Fin (repDimNat τ),
            ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i')‖ ^ 2 := by
          simpa only [one_mul] using hterm_le
      _ ≤ (repDimNat τ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
            ∑ i' : Fin (repDimNat τ), ∑ j' : Fin (repDimNat τ),
              ‖vectorFourier (f.toLp : G → A) τ (repBasis τ j') (repBasis τ i')‖ ^ 2 := by
          have hw : (1 + (0 : ℝ) ^ 2) ^ s = 1 := by norm_num
          rw [hw]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdim_ge zero_le_one)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ‖f‖ ^ 2 := hle_tsum
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_sq_sub_circleHarmonicSeq (s : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ‖circleHarmonicSeq s n - circleHarmonicSeq s m‖ ^ 2 =
      ∑ k ∈ Finset.Ico m n, ((k + 1 : ℝ)⁻¹) ^ 2 := by
  classical
  let S : Finset (UnitaryDual (Multiplicative (AddCircle (1 : ℝ)))) :=
    (Finset.Ico m n).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ))
  refine norm_sq_sobolev_circleEll1_finset s (Finset.Ico m n)
    (circleHarmonicSeq s n - circleHarmonicSeq s m) fun σ ↦ ?_
  rw [SobolevSpace.toLp_sub, vectorFourier_congr_ae (Lp.coeFn_sub _ _) σ,
    vectorFourier_sub ((Lp.memLp (circleHarmonicSeq s n).toLp).integrable one_le_two)
      ((Lp.memLp (circleHarmonicSeq s m).toLp).integrable one_le_two) σ,
    vectorFourier_circleHarmonicSeq, vectorFourier_circleHarmonicSeq]
  by_cases hmem : σ ∈ S
  · rw [ite_eq_left hmem]
    rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    have hkn : circleDualEquivInt.symm (k : ℤ) ∈
        (Finset.range n).image (fun j : ℕ ↦ circleDualEquivInt.symm (j : ℤ)) :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk.2, rfl⟩
    have hkm : circleDualEquivInt.symm (k : ℤ) ∉
        (Finset.range m).image (fun j : ℕ ↦ circleDualEquivInt.symm (j : ℤ)) := by
      intro hmem_m
      rcases Finset.mem_image.mp hmem_m with ⟨j, hj, hj_eq⟩
      have hkj : j = k := by exact_mod_cast circleDualEquivInt.symm.injective hj_eq
      rw [hkj] at hj
      exact absurd (Finset.mem_range.mp hj) (not_lt_of_ge hk.1)
    rw [ite_eq_left hkn, ite_eq_right hkm, sub_zero]
  · rw [ite_eq_right hmem]
    by_cases hkn : σ ∈ (Finset.range n).image (fun j : ℕ ↦ circleDualEquivInt.symm (j : ℤ))
    · rcases Finset.mem_image.mp hkn with ⟨k, hk, rfl⟩
      have hkm_nat : k < m := by
        by_contra! hge
        exact hmem (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hge, Finset.mem_range.mp hk⟩,
          rfl⟩)
      have hkm : circleDualEquivInt.symm (k : ℤ) ∈
          (Finset.range m).image (fun j : ℕ ↦ circleDualEquivInt.symm (j : ℤ)) :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkm_nat, rfl⟩
      rw [ite_eq_left hkn, ite_eq_left hkm, sub_self]
    · have hkm : σ ∉ (Finset.range m).image (fun j : ℕ ↦ circleDualEquivInt.symm (j : ℤ)) := by
        intro hmem_m
        rcases Finset.mem_image.mp hmem_m with ⟨j, hj, rfl⟩
        exact hkn (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), rfl⟩)
      rw [ite_eq_right hkn, ite_eq_right hkm, sub_zero]

/-- On `G = Multiplicative (AddCircle (1 : ℝ))`, `A = lp (fun _ : ℕ ↦ ℂ) 1`, and `γ = 0`,
`circleHarmonicSeq s` is Cauchy in `SobolevSpace G A γ s` yet does not converge in
`SobolevSpace G A γ s`, so `SobolevSpace G A γ s` is not complete for any `s : ℝ`. -/
theorem erratum_sobolev_not_complete_non_hilbert (s : ℝ) :
    (∃ seq : ℕ → SobolevSpace (Multiplicative (AddCircle (1 : ℝ)))
        (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s,
      CauchySeq seq ∧ ¬ ∃ f, Tendsto seq atTop (𝓝 f)) ∧
    ¬ CompleteSpace (SobolevSpace (Multiplicative (AddCircle (1 : ℝ)))
      (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s) := by
  classical
  have hcauchy : CauchySeq (circleHarmonicSeq s) := by
    let psum : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℝ)⁻¹) ^ 2
    have hpsum_cauchy : CauchySeq psum :=
      summable_inv_succ_sq.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hpsum_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpsum_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    have hdist_le : ∀ {a b : ℕ}, a ≤ b → N ≤ a → N ≤ b →
        dist (circleHarmonicSeq s a) (circleHarmonicSeq s b) < ε := fun {a b} hab ha hb ↦ by
      have hdist_sq : dist (circleHarmonicSeq s a) (circleHarmonicSeq s b) ^ 2 < ε ^ 2 := by
        rw [dist_comm, dist_eq_norm, norm_sq_sub_circleHarmonicSeq s hab]
        have hsub : ∑ k ∈ Finset.Ico a b, ((k + 1 : ℝ)⁻¹) ^ 2 = psum b - psum a := by
          dsimp only [psum]
          rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ((k + 1 : ℝ)⁻¹) ^ 2) hab]
          ring
        rw [hsub]
        exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN b hb a ha)
      nlinarith [dist_nonneg (x := circleHarmonicSeq s a) (y := circleHarmonicSeq s b)]
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hdist_le hmn hm hn
    · rw [dist_comm]; exact hdist_le hnm hn hm
  have hno_lim : ¬ ∃ f : SobolevSpace (Multiplicative (AddCircle (1 : ℝ)))
      (lp (fun _ : ℕ ↦ ℂ) 1) (fun _ ↦ 0) s, Tendsto (circleHarmonicSeq s) atTop (𝓝 f) := by
    rintro ⟨f, hf⟩
    have hf_four : ∀ τ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ))),
        vectorFourier (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) τ =
          circleEll1Coeff τ := by
      intro τ
      have hdim1 : repDimNat τ = 1 := repDimNat_eq_one_of_commGroup τ
      let i₀ : Fin (repDimNat τ) := ⟨0, repDimNat_pos τ⟩
      have huniq : ∀ j : Fin (repDimNat τ), j = i₀ := fun j ↦ Fin.ext (by omega)
      refine sesqMap_ext_basis fun j i ↦ ?_
      rw [huniq j, huniq i]
      let n := circleDualEquivInt τ
      let N₀ := n.toNat + 1
      have hconst : ∀ N ≥ N₀,
          vectorFourier ((circleHarmonicSeq s N).toLp :
            Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) τ =
            circleEll1Coeff τ := by
        intro N hN
        rw [vectorFourier_circleHarmonicSeq]
        by_cases hn0 : 0 ≤ n
        · have hmem : τ ∈ (Finset.range N).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ)) :=
            Finset.mem_image.mpr ⟨n.toNat, Finset.mem_range.mpr (by omega), by
              rw [Int.toNat_of_nonneg hn0]; exact circleDualEquivInt.symm_apply_apply τ⟩
          rw [ite_eq_left hmem]
        · have hnot : ∀ k : ℕ, τ ≠ circleDualEquivInt.symm (k : ℤ) := fun k hk ↦ by
            have hk' : n = k := by
              simpa [n] using congrArg circleDualEquivInt hk
            omega
          have hmem : τ ∉
              (Finset.range N).image (fun k : ℕ ↦ circleDualEquivInt.symm (k : ℤ)) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
            exact hnot k hk.symm
          rw [ite_eq_right hmem, circleEll1Coeff_of_not_nat hnot]
      have hbound : ∀ N ≥ N₀,
          ‖vectorFourier (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
              τ (repBasis τ i₀) (repBasis τ i₀) -
            circleEll1Coeff τ (repBasis τ i₀) (repBasis τ i₀)‖ ≤
            ‖f - circleHarmonicSeq s N‖ := fun N hN ↦ by
        rw [← hconst N hN]
        have hsub :
            vectorFourier (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
                τ (repBasis τ i₀) (repBasis τ i₀) -
              vectorFourier ((circleHarmonicSeq s N).toLp :
                Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
                τ (repBasis τ i₀) (repBasis τ i₀) =
              vectorFourier ((f - circleHarmonicSeq s N).toLp :
                Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
                τ (repBasis τ i₀) (repBasis τ i₀) := by
          rw [SobolevSpace.toLp_sub, vectorFourier_congr_ae (Lp.coeFn_sub _ _) τ,
            vectorFourier_sub ((Lp.memLp f.toLp).integrable one_le_two)
              ((Lp.memLp (circleHarmonicSeq s N).toLp).integrable one_le_two) τ]
          rfl
        rw [hsub]
        exact norm_sobolev_zeroWeight_basis_le s (f - circleHarmonicSeq s N) τ i₀ i₀
      have htend0 : Tendsto (fun N ↦ ‖f - circleHarmonicSeq s N‖) atTop (𝓝 0) := by
        simpa [dist_comm, dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hf)
      have hle0 :
          ‖vectorFourier (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1)
              τ (repBasis τ i₀) (repBasis τ i₀) -
            circleEll1Coeff τ (repBasis τ i₀) (repBasis τ i₀)‖ ≤ 0 :=
        ge_of_tendsto htend0 (eventually_atTop.mpr ⟨N₀, hbound⟩)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
    have hae_coord : ∀ k : ℕ, ∀ᵐ x ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ))),
        (f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) x k =
          (fourier (k : ℤ) (Multiplicative.toAdd x) : ℂ) * ((k + 1 : ℝ)⁻¹ : ℂ) := by
      intro k
      let πk : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k
      let gk : C(Multiplicative (AddCircle (1 : ℝ)), ℂ) :=
        vectorFourierSynthesis {circleDualEquivInt.symm (k : ℤ)}
          (fun ν ↦ sesqMapOfMatrix ν fun _ _ ↦ ((k + 1 : ℝ)⁻¹ : ℂ))
      have hgk_val : ∀ x : Multiplicative (AddCircle (1 : ℝ)),
          gk x =
            (fourier (k : ℤ) (Multiplicative.toAdd x) : ℂ) * ((k + 1 : ℝ)⁻¹ : ℂ) := by
        intro x
        dsimp only [gk]
        rw [vectorFourierSynthesis_apply, Finset.sum_singleton]
        let σ := circleDualEquivInt.symm (k : ℤ)
        rw [sum_fin_repDim_comm σ,
          show (repDimNat σ : ℂ) = 1 by rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one],
          one_smul, sesqMapOfMatrix_basis, (repHom_circleDualEquivInt_symm_basis k x).2,
          smul_eq_mul]
      have hdiff_four : ∀ τ : UnitaryDual (Multiplicative (AddCircle (1 : ℝ))),
          vectorFourier ((fun x ↦ πk ((f.toLp :
            Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) x)) - (gk : _ → ℂ)) τ =
            0 := by
        intro τ
        have hint_f : Integrable (fun x ↦ πk ((f.toLp :
            Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) x))
            (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
          πk.integrable_comp ((Lp.memLp f.toLp).integrable one_le_two)
        have hint_gk : Integrable (gk : Multiplicative (AddCircle (1 : ℝ)) → ℂ)
            (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
          (gk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [vectorFourier_sub hint_f hint_gk τ, sub_eq_zero]
        have hdim1 : repDimNat τ = 1 := repDimNat_eq_one_of_commGroup τ
        let i₀ : Fin (repDimNat τ) := ⟨0, repDimNat_pos τ⟩
        have huniq : ∀ j : Fin (repDimNat τ), j = i₀ := fun j ↦ Fin.ext (by omega)
        refine sesqMap_ext_basis fun j i ↦ ?_
        rw [huniq j, huniq i,
          ← vectorFourier_clm_comp πk ((Lp.memLp f.toLp).integrable one_le_two), hf_four τ]
        dsimp only [gk]
        rw [vectorFourier_vectorFourierSynthesis (Classical.decEq _)]
        by_cases hτ : τ = circleDualEquivInt.symm (k : ℤ)
        · subst hτ
          rw [ite_eq_left (Finset.mem_singleton_self _), circleEll1Coeff_κ,
            sesqMapOfMatrix_basis, sesqMapOfMatrix_basis, map_smul]
          change ((k + 1 : ℝ)⁻¹ : ℂ) •
            (lp.single (E := fun _ : ℕ ↦ ℂ) (1 : ℝ≥0∞) k (1 : ℂ) k) = ((k + 1 : ℝ)⁻¹ : ℂ)
          simp [lp.single_apply]
        · have hnot : τ ∉ ({circleDualEquivInt.symm (k : ℤ)} : Finset _) := by
            simpa using hτ
          rw [ite_eq_right hnot, zero_apply, zero_apply]
          by_cases hex : ∃ m : ℕ, τ = circleDualEquivInt.symm (m : ℤ)
          · rcases hex with ⟨m, rfl⟩
            have hmk : m ≠ k := fun hm ↦ hτ (by rw [hm])
            rw [circleEll1Coeff_κ, sesqMapOfMatrix_basis, map_smul]
            change ((m + 1 : ℝ)⁻¹ : ℂ) •
              (lp.single (E := fun _ : ℕ ↦ ℂ) (1 : ℝ≥0∞) m (1 : ℂ) k) = 0
            simp [lp.single_apply, hmk.symm]
          · push Not at hex
            rw [circleEll1Coeff_of_not_nat hex, zero_apply, zero_apply, map_zero]
      have hae0 := ae_eq_zero_of_vectorFourier_eq_zero
        ((πk.integrable_comp ((Lp.memLp f.toLp).integrable one_le_two)).sub
          (gk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
        hdiff_four
      filter_upwards [hae0] with x hx
      have heq := sub_eq_zero.mp hx
      exact heq.trans (hgk_val x)
    obtain ⟨x, hx⟩ := (ae_all_iff.mpr hae_coord).exists
    have hmem : Summable fun k : ℕ ↦ ‖(f.toLp :
        Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) x k‖ := by
      have hℓp := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp
        (lp.memℓp ((f.toLp : Multiplicative (AddCircle (1 : ℝ)) → lp (fun _ : ℕ ↦ ℂ) 1) x))
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hℓp
    have hinv_sum : Summable fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ := by
      refine hmem.congr fun k ↦ ?_
      rw [hx k, norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hnat_sum : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp <| by
        simpa [Nat.cast_add, Nat.cast_one] using hinv_sum
    exact Real.not_summable_natCast_inv hnat_sum
  refine ⟨⟨circleHarmonicSeq s, hcauchy, hno_lim⟩, fun hcomp ↦ ?_⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact hno_lim ⟨f, hf⟩

end CircleEllOneCounterexamples

/-! ### Joint intended-domain non-vacuity witnesses on $S_3$ and $S^1$ -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness on the non-abelian finite discrete group
$G = S_3$ (`Equiv.Perm (Fin 3)`), complex Hilbert target `A = EuclideanSpace ℂ (Fin 2)`, weight
`γ σ = (repDimNat σ : ℝ)`, and Sobolev exponent `s = 2`: all hypotheses of
`UnitaryDual`, `AssiamouaSpace`, `TensorAssiamouaSpace`, `vectorPlancherelEquiv`,
`tensorPlancherelEquiv`, `SobolevSpace`, `completeSpace_sobolevSpace`, `sobolevToLpCLM`, and
`sobolevToContinuousMapCLM` hold jointly with a nontrivial nonzero witness `f`. -/
theorem nonvacuous_sobolev_nonabelian_perm3 :
    let G := Equiv.Perm (Fin 3)
    let A := EuclideanSpace ℂ (Fin 2)
    let γ : UnitaryDual G → ℝ := fun σ ↦ (repDimNat σ : ℝ)
    (∃ σ : UnitaryDual G, 2 ≤ repDimNat σ) ∧
      CompleteSpace (SobolevSpace G A γ 2) ∧
      ∃ hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (2 : ℝ),
        ∃ f : SobolevSpace G A γ 2,
          f ≠ 0 ∧ 0 < ‖f‖ ∧ 0 < ‖f.toLp‖ ∧ ‖f.toLp‖ ≤ ‖f‖ ∧
            sobolevToContinuousMapCLM hsumm f ≠ 0 ∧
            ‖tensorPlancherelEquiv f.toLp‖ = ‖f.toLp‖ := by
  classical
  let G := Equiv.Perm (Fin 3)
  let A := EuclideanSpace ℂ (Fin 2)
  let γ : UnitaryDual G → ℝ := fun σ ↦ (repDimNat σ : ℝ)
  have _ : Finite (UnitaryDual G) := TauCeti.finite_irrepClass ℂ G
  have hsumm : Summable fun σ : UnitaryDual G ↦
      (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (2 : ℝ) := Summable.of_finite
  obtain ⟨σ₀, hσ₀⟩ := exists_repDimNat_ge_two_perm3
  let v₀ : A := EuclideanSpace.single 0 (1 : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrArg (fun x : A ↦ x 0) h0
    simp [v₀] at this
  let g : C(G, A) := vectorFourierSynthesis {σ₀} (fun τ ↦ sesqMapOfMatrix τ fun _ _ ↦ v₀)
  let fLp : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM 2 g
  have hf_mem : MemSobolev γ 2 fLp := by
    rw [memSobolev_iff, memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    exact Summable.of_finite
  let f : SobolevSpace G A γ 2 := ⟨fLp, hf_mem⟩
  let i₀ : Fin (repDimNat σ₀) := ⟨0, repDimNat_pos σ₀⟩
  have hfour0 : vectorFourier (f.toLp : G → A) σ₀ (repBasis σ₀ i₀) (repBasis σ₀ i₀) = v₀ := by
    change vectorFourier (fLp : G → A) σ₀ (repBasis σ₀ i₀) (repBasis σ₀ i₀) = v₀
    rw [vectorFourier_congr_ae (coeFn_continuousMapToLpCLM 2 g) σ₀,
      vectorFourier_vectorFourierSynthesis (Classical.decEq _),
      ite_eq_left (Finset.mem_singleton_self _), sesqMapOfMatrix_basis]
  have hfLp_ne : f.toLp ≠ 0 := by
    intro h0
    have hzero : vectorFourier (f.toLp : G → A) σ₀ (repBasis σ₀ i₀) (repBasis σ₀ i₀) = 0 := by
      rw [vectorFourier_congr_ae (h0 ▸ Lp.coeFn_zero A 2 (TauCeti.haarProb G)) σ₀,
        vectorFourier_zero, zero_apply, zero_apply]
    exact hv₀_ne (hfour0.symm.trans hzero)
  have hf_ne : f ≠ 0 := fun h0 ↦ hfLp_ne (by simpa using congrArg SobolevSpace.toLp h0)
  have hf_cont_ne : sobolevToContinuousMapCLM hsumm f ≠ 0 := fun h0 ↦ hfLp_ne <| by
    have h2 := continuousMapToLpCLM_sobolevToContinuousMapCLM hsumm f
    rw [h0, map_zero] at h2
    exact h2.symm
  exact ⟨⟨σ₀, hσ₀⟩, completeSpace_sobolevSpace (by norm_num), hsumm, f, hf_ne,
    norm_pos_iff.mpr hf_ne, norm_pos_iff.mpr hfLp_ne, norm_toLp_le_sobolevSpace (by norm_num) f,
    hf_cont_ne, norm_tensorPlancherelEquiv f.toLp⟩

/-- Joint intended-domain non-vacuity witness on the infinite compact connected abelian group
$G = S^1$ (`Multiplicative (AddCircle (1 : ℝ))`), complex Hilbert target
`A = EuclideanSpace ℂ (Fin 2)`, weight `γ σ = (circleDualEquivInt σ : ℝ)`, and Sobolev exponent
`s = 1`: all hypotheses of `UnitaryDual`, `AssiamouaSpace`, `TensorAssiamouaSpace`,
`vectorPlancherelEquiv`, `tensorPlancherelEquiv`, `SobolevSpace`, `completeSpace_sobolevSpace`,
`sobolevToLpCLM`, and `sobolevToContinuousMapCLM` hold jointly with a nontrivial nonzero witness
`f`. -/
theorem nonvacuous_sobolev_infinite_circle :
    let G := Multiplicative (AddCircle (1 : ℝ))
    let A := EuclideanSpace ℂ (Fin 2)
    let γ : UnitaryDual G → ℝ := fun σ ↦ (circleDualEquivInt σ : ℝ)
    Infinite (UnitaryDual G) ∧
      CompleteSpace (SobolevSpace G A γ 1) ∧
      ∃ hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (1 : ℝ),
        ∃ f : SobolevSpace G A γ 1,
          f ≠ 0 ∧ 0 < ‖f‖ ∧ 0 < ‖f.toLp‖ ∧ ‖f.toLp‖ ≤ ‖f‖ ∧
            sobolevToContinuousMapCLM hsumm f ≠ 0 ∧
            ‖tensorPlancherelEquiv f.toLp‖ = ‖f.toLp‖ := by
  classical
  let G := Multiplicative (AddCircle (1 : ℝ))
  let A := EuclideanSpace ℂ (Fin 2)
  let γ : UnitaryDual G → ℝ := fun σ ↦ (circleDualEquivInt σ : ℝ)
  have hsumm_int : Summable fun n : ℤ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
    have h2 : Summable fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.mpr (by decide)
    have hev : ∀ᶠ n : ℤ in cofinite, ‖(1 : ℝ) / (1 + (n : ℝ) ^ 2)‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_
      rw [Set.mem_ofPred_eq] at hn
      rw [Set.mem_singleton_iff]
      by_contra hn0
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn0)
      have hn_nonneg : 0 ≤ (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by positivity
      exact hn <| (Real.norm_of_nonneg hn_nonneg).le.trans
        (div_le_div_of_nonneg_left zero_le_one hpos (by linarith))
    exact h2.of_norm_bounded_eventually hev
  have hsumm :
      Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (1 : ℝ) := by
    have heq : (fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) ^ 3 / (1 + γ σ ^ 2) ^ (1 : ℝ)) =
        (fun n : ℤ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2)) ∘ circleDualEquivInt := by
      funext σ
      simp only [Function.comp_apply, γ]
      rw [repDimNat_eq_one_of_commGroup σ, Nat.cast_one, one_pow, Real.rpow_one]
    rw [heq, circleDualEquivInt.summable_iff]
    exact hsumm_int
  let σ₁ : UnitaryDual G := circleDualEquivInt.symm 1
  let v₀ : A := EuclideanSpace.single 0 (1 : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrArg (fun x : A ↦ x 0) h0
    simp [v₀] at this
  let g : C(G, A) := vectorFourierSynthesis {σ₁} (fun τ ↦ sesqMapOfMatrix τ fun _ _ ↦ v₀)
  let fLp : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM 2 g
  have hf_mem : MemSobolev γ 1 fLp := by
    rw [memSobolev_iff, memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    refine summable_of_ne_finset_zero (s := {σ₁}) fun τ hτ ↦ ?_
    rw [sobolevWeightedFourier_congr_ae γ 1 (coeFn_continuousMapToLpCLM 2 g),
      sobolevWeightedFourier_apply, vectorFourier_vectorFourierSynthesis (Classical.decEq _),
      ite_eq_right hτ, smul_zero]
    simp
  let f : SobolevSpace G A γ 1 := ⟨fLp, hf_mem⟩
  let i₀ : Fin (repDimNat σ₁) := ⟨0, repDimNat_pos σ₁⟩
  have hfour1 : vectorFourier (f.toLp : G → A) σ₁ (repBasis σ₁ i₀) (repBasis σ₁ i₀) = v₀ := by
    change vectorFourier (fLp : G → A) σ₁ (repBasis σ₁ i₀) (repBasis σ₁ i₀) = v₀
    rw [vectorFourier_congr_ae (coeFn_continuousMapToLpCLM 2 g) σ₁,
      vectorFourier_vectorFourierSynthesis (Classical.decEq _),
      ite_eq_left (Finset.mem_singleton_self _), sesqMapOfMatrix_basis]
  have hfLp_ne : f.toLp ≠ 0 := by
    intro h0
    have hzero : vectorFourier (f.toLp : G → A) σ₁ (repBasis σ₁ i₀) (repBasis σ₁ i₀) = 0 := by
      rw [vectorFourier_congr_ae (h0 ▸ Lp.coeFn_zero A 2 (TauCeti.haarProb G)) σ₁,
        vectorFourier_zero, zero_apply, zero_apply]
    exact hv₀_ne (hfour1.symm.trans hzero)
  have hf_ne : f ≠ 0 := fun h0 ↦ hfLp_ne (by simpa using congrArg SobolevSpace.toLp h0)
  have hf_cont_ne : sobolevToContinuousMapCLM hsumm f ≠ 0 := fun h0 ↦ hfLp_ne <| by
    have h2 := continuousMapToLpCLM_sobolevToContinuousMapCLM hsumm f
    rw [h0, map_zero] at h2
    exact h2.symm
  exact ⟨infinite_unitaryDual_circle, completeSpace_sobolevSpace zero_le_one, hsumm, f, hf_ne,
    norm_pos_iff.mpr hf_ne, norm_pos_iff.mpr hfLp_ne, norm_toLp_le_sobolevSpace zero_le_one f,
    hf_cont_ne, norm_tensorPlancherelEquiv f.toLp⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_15211
