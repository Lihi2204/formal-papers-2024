module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Papers.arxiv_2402_11116.LiePoissonBracket

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Jacobi Identity and Polynomial Lie–Poisson Realization

This module formalizes the Jacobi identity and Lie–Poisson realization for the noncanonical fluid
bracket in Section 2.2 (`\label{ssec:SIPbkt}`, lines 484–516) of
`arXiv:2402.11116v1` under standard Lean axioms:

1. **Jacobi identity and test-variation Lie algebra**: `lieTestBracket_jacobi_on`,
   `lieTestBracket_jacobi`, closure of `IsTestVariation Ω`, and `LieAlgebra ℝ ↥(TestLieAlgebra Ω)`.
2. **Morrison's functional Jacobi theorem**: `morrison_lie_poisson_jacobi`, cancelling symmetric
   Hessian terms `(HF, HG, HH)` on smooth test variations.
3. **Polynomial Lie–Poisson realization**: `geObservableEval`, `gePoissonBracket_geObservableEval`,
   and the unconditional Jacobi identity `gePoissonBracket_jacobi_geObservableEval`.

## Main declarations

- `Papers.arxiv_2402_11116.lieTestBracket_jacobi_on`,
  `Papers.arxiv_2402_11116.lieTestBracket_jacobi`,
  `Papers.arxiv_2402_11116.isTestVariation_lieTestBracket`,
  `Papers.arxiv_2402_11116.morrison_lie_poisson_jacobi`,
  `Papers.arxiv_2402_11116.TestLieAlgebra`, `Papers.arxiv_2402_11116.ContPhaseSpace`,
  `Papers.arxiv_2402_11116.geObservableEval`, `Papers.arxiv_2402_11116.extendContObservable`,
  `Papers.arxiv_2402_11116.exists_hasVariationalDerivOn_geObservableEval`,
  `Papers.arxiv_2402_11116.gePoissonBracket_geObservableEval`,
  `Papers.arxiv_2402_11116.gePoissonBracket_jacobi_geObservableEval`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:SIPbkt}`
  (lines 484–516): Jacobi identity for `\label{PB1}`, Morrison's functional Jacobi calculation,
  and polynomial Lie–Poisson realization.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Jacobi Identity on `PhaseSpace` and Closure of Test Variations -/

private lemma lieDeriv_comm_jacobi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v w : Space3 → Space3} {f g h : Space3 → E} {x : Space3}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    (fderiv ℝ h x (fderiv ℝ v x (u x) - fderiv ℝ u x (v x)) -
        fderiv ℝ (fun y ↦ fderiv ℝ g y (u y) - fderiv ℝ f y (v y)) x (w x)) +
      (fderiv ℝ g x (fderiv ℝ u x (w x) - fderiv ℝ w x (u x)) -
        fderiv ℝ (fun y ↦ fderiv ℝ f y (w y) - fderiv ℝ h y (u y)) x (v x)) +
      (fderiv ℝ f x (fderiv ℝ w x (v x) - fderiv ℝ v x (w x)) -
        fderiv ℝ (fun y ↦ fderiv ℝ h y (v y) - fderiv ℝ g y (w y)) x (u x)) = 0 := by
  have expand : ∀ {a b : Space3 → Space3} {p : Space3 → E},
      ContDiffAt ℝ 2 a x → ContDiffAt ℝ 2 p x →
      fderiv ℝ (fun y ↦ fderiv ℝ p y (a y)) x (b x) =
        fderiv ℝ p x (fderiv ℝ a x (b x)) + fderiv ℝ (fderiv ℝ p) x (b x) (a x) := by
    intro a b p ha hp
    have hp' := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd := (hp'.hasFDerivAt.clm_apply (ha.differentiableAt (by simp)).hasFDerivAt).fderiv
    simpa [add_apply] using congr_arg (fun L : Space3 →L[ℝ] E ↦ L (b x)) hfd
  have dsub : ∀ {a b : Space3 → Space3} {p q : Space3 → E},
      ContDiffAt ℝ 2 a x → ContDiffAt ℝ 2 b x → ContDiffAt ℝ 2 p x → ContDiffAt ℝ 2 q x →
      fderiv ℝ (fun y ↦ fderiv ℝ q y (a y) - fderiv ℝ p y (b y)) x =
        fderiv ℝ (fun y ↦ fderiv ℝ q y (a y)) x -
          fderiv ℝ (fun y ↦ fderiv ℝ p y (b y)) x := by
    intro a b p q ha hb hp hq
    have d1 := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (ha.differentiableAt (by simp))
    have d2 := ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (hb.differentiableAt (by simp))
    exact (d1.hasFDerivAt.sub d2.hasFDerivAt).fderiv
  rw [dsub hu hv hf hg, dsub hw hu hh hf, dsub hv hw hg hh,
    sub_apply, sub_apply, sub_apply,
    expand hu hg, expand hv hf, expand hw hf, expand hu hh, expand hv hh, expand hw hg]
  simp only [map_sub]
  rw [(hf.isSymmSndFDerivAt (by simp)).eq (w x) (v x),
    (hg.isSymmSndFDerivAt (by simp)).eq (w x) (u x),
    (hh.isSymmSndFDerivAt (by simp)).eq (v x) (u x)]
  abel

/-- Pointwise Jacobi identity for `lieTestBracket` on an open domain `Ω` for `C²` fields. -/
theorem lieTestBracket_jacobi_on {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ η ζ : PhaseSpace}
    (hξ : SmoothPhaseFieldOn 2 Ω ξ) (hη : SmoothPhaseFieldOn 2 Ω η)
    (hζ : SmoothPhaseFieldOn 2 Ω ζ) {x : Space3} (hx : x ∈ Ω) :
    (lieTestBracket (lieTestBracket ξ η) ζ +
        lieTestBracket (lieTestBracket ζ ξ) η +
        lieTestBracket (lieTestBracket η ζ) ξ).1 x = 0 ∧
      (lieTestBracket (lieTestBracket ξ η) ζ +
        lieTestBracket (lieTestBracket ζ ξ) η +
        lieTestBracket (lieTestBracket η ζ) ξ).2.1 x = 0 ∧
      (lieTestBracket (lieTestBracket ξ η) ζ +
        lieTestBracket (lieTestBracket ζ ξ) η +
        lieTestBracket (lieTestBracket η ζ) ξ).2.2.1 x = 0 ∧
      (lieTestBracket (lieTestBracket ξ η) ζ +
        lieTestBracket (lieTestBracket ζ ξ) η +
        lieTestBracket (lieTestBracket η ζ) ξ).2.2.2 x = 0 := by
  rw [smoothPhaseFieldOn_iff] at hξ hη hζ
  have hU := hΩ.mem_nhds hx
  have hconv : ∀ (v : Space3) (p : Space3 → ℝ) (y : Space3),
      ⟪v, ∇ p y⟫ = fderiv ℝ p y v := fun v p y ↦ by
    rw [real_inner_comm, inner_gradient_left]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, lieTestBracket_def, hconv]
  have du := hξ.1.contDiffAt hU
  have dv := hη.1.contDiffAt hU
  have dw := hζ.1.contDiffAt hU
  exact ⟨lieDeriv_comm_jacobi du dv dw du dv dw,
    lieDeriv_comm_jacobi du dv dw
      (hξ.2.1.contDiffAt hU) (hη.2.1.contDiffAt hU) (hζ.2.1.contDiffAt hU),
    lieDeriv_comm_jacobi du dv dw
      (hξ.2.2.1.contDiffAt hU) (hη.2.2.1.contDiffAt hU) (hζ.2.2.1.contDiffAt hU),
    lieDeriv_comm_jacobi du dv dw
      (hξ.2.2.2.contDiffAt hU) (hη.2.2.2.contDiffAt hU) (hζ.2.2.2.contDiffAt hU)⟩

/-- Global Jacobi identity for `lieTestBracket` on `C²` fields on `Space3`. -/
theorem lieTestBracket_jacobi {ξ η ζ : PhaseSpace}
    (hξ : SmoothPhaseFieldOn 2 Set.univ ξ) (hη : SmoothPhaseFieldOn 2 Set.univ η)
    (hζ : SmoothPhaseFieldOn 2 Set.univ ζ) :
    lieTestBracket (lieTestBracket ξ η) ζ +
      lieTestBracket (lieTestBracket ζ ξ) η +
      lieTestBracket (lieTestBracket η ζ) ξ = 0 := by
  have h := fun x ↦ lieTestBracket_jacobi_on isOpen_univ hξ hη hζ (Set.mem_univ x)
  exact Prod.ext (funext fun x ↦ (h x).1) (Prod.ext (funext fun x ↦ (h x).2.1)
    (Prod.ext (funext fun x ↦ (h x).2.2.1) (funext fun x ↦ (h x).2.2.2)))

/-- The zero phase field is a compactly supported smooth test variation in `Ω`. -/
theorem isTestVariation_zero (Ω : Set Space3) : IsTestVariation Ω 0 := by
  rw [isTestVariation_iff]
  exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    HasCompactSupport.zero, HasCompactSupport.zero, HasCompactSupport.zero,
    HasCompactSupport.zero, by simp, by simp, by simp, by simp⟩

/-- Closure of `IsTestVariation Ω` under negation. -/
theorem isTestVariation_neg {Ω : Set Space3} {ξ : PhaseSpace} (h : IsTestVariation Ω ξ) :
    IsTestVariation Ω (-ξ) := by
  rw [isTestVariation_iff] at h ⊢
  rcases h with ⟨d1, d2, d3, d4, k1, k2, k3, k4, s1, s2, s3, s4⟩
  exact ⟨d1.neg, d2.neg, d3.neg, d4.neg, k1.neg, k2.neg, k3.neg, k4.neg,
    by simpa using s1, by simpa using s2, by simpa using s3, by simpa using s4⟩

/-- Closure of `IsTestVariation Ω` under scalar multiplication. -/
theorem isTestVariation_smul {Ω : Set Space3} (c : ℝ) {ξ : PhaseSpace}
    (h : IsTestVariation Ω ξ) : IsTestVariation Ω (c • ξ) := by
  rw [isTestVariation_iff] at h ⊢
  rcases h with ⟨d1, d2, d3, d4, k1, k2, k3, k4, s1, s2, s3, s4⟩
  have hts : ∀ {E : Type} [Zero E] [SMulZeroClass ℝ E] [TopologicalSpace E] (f : Space3 → E),
      tsupport (c • f) ⊆ tsupport f := fun f ↦
    closure_minimal (fun x hx ↦ subset_tsupport f fun h0 ↦ hx (by simp [h0]))
      (isClosed_tsupport f)
  exact ⟨contDiff_const.smul d1, contDiff_const.smul d2, contDiff_const.smul d3,
    contDiff_const.smul d4, k1.smul_left, k2.smul_left, k3.smul_left, k4.smul_left,
    (hts ξ.1).trans s1, (hts ξ.2.1).trans s2, (hts ξ.2.2.1).trans s3, (hts ξ.2.2.2).trans s4⟩

/-- Closure of `IsTestVariation Ω` under addition. -/
theorem isTestVariation_add {Ω : Set Space3} {ξ η : PhaseSpace}
    (hξ : IsTestVariation Ω ξ) (hη : IsTestVariation Ω η) : IsTestVariation Ω (ξ + η) := by
  rw [isTestVariation_iff] at hξ hη ⊢
  rcases hξ with ⟨d1, d2, d3, d4, k1, k2, k3, k4, s1, s2, s3, s4⟩
  rcases hη with ⟨e1, e2, e3, e4, l1, l2, l3, l4, t1, t2, t3, t4⟩
  exact ⟨d1.add e1, d2.add e2, d3.add e3, d4.add e4, k1.add l1, k2.add l2, k3.add l3,
    k4.add l4, (tsupport_add _ _).trans (Set.union_subset s1 t1),
    (tsupport_add _ _).trans (Set.union_subset s2 t2),
    (tsupport_add _ _).trans (Set.union_subset s3 t3),
    (tsupport_add _ _).trans (Set.union_subset s4 t4)⟩

/-- Closure of `IsTestVariation Ω` under subtraction. -/
theorem isTestVariation_sub {Ω : Set Space3} {ξ η : PhaseSpace}
    (hξ : IsTestVariation Ω ξ) (hη : IsTestVariation Ω η) : IsTestVariation Ω (ξ - η) := by
  simpa [sub_eq_add_neg] using isTestVariation_add hξ (isTestVariation_neg hη)

private lemma contDiff_gradient_top {f : Space3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (∇ f) := by
  have heq : ∇ f = fun x ↦ ∑ i : Fin 3, fderiv ℝ f x (stdBasis3 i) • stdBasis3 i := by
    ext x; conv_lhs => rw [← sum_stdBasis3_smul (∇ f x)]
    simp [← inner_stdBasis3_right (∇ f x), inner_gradient_left]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).smul contDiff_const

/-- Closure of `IsTestVariation Ω` under the semidirect-product Lie bracket `lieTestBracket`. -/
theorem isTestVariation_lieTestBracket {Ω : Set Space3} {ξ η : PhaseSpace}
    (hξ : IsTestVariation Ω ξ) (hη : IsTestVariation Ω η) :
    IsTestVariation Ω (lieTestBracket ξ η) := by
  rw [lieTestBracket_def, isTestVariation_iff]
  rw [isTestVariation_iff] at hξ hη
  rcases hξ with ⟨d1, d2, d3, d4, k1, _, _, _, s1, _, _, _⟩
  rcases hη with ⟨e1, e2, e3, e4, l1, _, _, _, t1, _, _, _⟩
  have cd1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ η.1 x (ξ.1 x) - fderiv ℝ ξ.1 x (η.1 x)) :=
    ((e1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply d1).sub
      ((d1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply e1)
  have cd2 := (d1.inner ℝ (contDiff_gradient_top e2)).sub (e1.inner ℝ (contDiff_gradient_top d2))
  have cd3 := (d1.inner ℝ (contDiff_gradient_top e3)).sub (e1.inner ℝ (contDiff_gradient_top d3))
  have cd4 := (d1.inner ℝ (contDiff_gradient_top e4)).sub (e1.inner ℝ (contDiff_gradient_top d4))
  have hsub : ∀ {E : Type} [Zero E] [TopologicalSpace E] (g : Space3 → E),
      (∀ x, ξ.1 x = 0 → η.1 x = 0 → g x = 0) →
      tsupport g ⊆ tsupport ξ.1 ∪ tsupport η.1 := by
    intro E _ _ g hg
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hnx
    exact hx (hg x (image_eq_zero_of_notMem_tsupport fun h ↦ hnx (Or.inl h))
      (image_eq_zero_of_notMem_tsupport fun h ↦ hnx (Or.inr h)))
  have hs1' := hsub (fun x ↦ fderiv ℝ η.1 x (ξ.1 x) - fderiv ℝ ξ.1 x (η.1 x))
    fun x hx1 hx2 ↦ by simp [hx1, hx2]
  have hsub_sc : ∀ f g : Space3 → ℝ,
      tsupport (fun x ↦ ⟪ξ.1 x, ∇ g x⟫ - ⟪η.1 x, ∇ f x⟫) ⊆ tsupport ξ.1 ∪ tsupport η.1 :=
    fun f g ↦ hsub _ fun x hx1 hx2 ↦ by simp [hx1, hx2]
  have hk_u : IsCompact (tsupport ξ.1 ∪ tsupport η.1) := k1.isCompact.union l1.isCompact
  have hs_u : tsupport ξ.1 ∪ tsupport η.1 ⊆ Ω := Set.union_subset s1 t1
  exact ⟨cd1, cd2, cd3, cd4,
    hk_u.of_isClosed_subset (isClosed_tsupport _) hs1',
    hk_u.of_isClosed_subset (isClosed_tsupport _) (hsub_sc ξ.2.1 η.2.1),
    hk_u.of_isClosed_subset (isClosed_tsupport _) (hsub_sc ξ.2.2.1 η.2.2.1),
    hk_u.of_isClosed_subset (isClosed_tsupport _) (hsub_sc ξ.2.2.2 η.2.2.2),
    hs1'.trans hs_u, (hsub_sc ξ.2.1 η.2.1).trans hs_u,
    (hsub_sc ξ.2.2.1 η.2.2.1).trans hs_u, (hsub_sc ξ.2.2.2 η.2.2.2).trans hs_u⟩

private lemma isTestVariation_smoothPhaseFieldOn (k : ℕ) {Ω S : Set Space3}
    {ξ : PhaseSpace} (h : IsTestVariation Ω ξ) : SmoothPhaseFieldOn k S ξ := by
  rw [isTestVariation_iff] at h; rw [smoothPhaseFieldOn_iff]
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact ⟨(h.1.of_le hk).contDiffOn, (h.2.1.of_le hk).contDiffOn,
    (h.2.2.1.of_le hk).contDiffOn, (h.2.2.2.1.of_le hk).contDiffOn⟩

/-! ### 2. Morrison's General Functional Jacobi Theorem -/

/-- Morrison's general functional Jacobi theorem for the Gibbs–Euler Lie–Poisson bracket:
for any functionals `F, G, H` on an open domain `Ω` whose variational derivatives at a `C¹` state
`ψ` are smooth compactly supported test fields and whose second-variation operators `HF, HG, HH`
are symmetric with respect to `l2Pairing Ω`, all Hessian terms cancel in pairs and the cyclic sum
`{{F, G}, H} + {{H, F}, G} + {{G, H}, F}` vanishes by `lieTestBracket_jacobi`. -/
theorem morrison_lie_poisson_jacobi {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) {F G H : PhaseSpace → ℝ} {ξF ξG ξH : PhaseSpace}
    {HF HG HH : PhaseSpace → PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hG : HasVariationalDerivOn Ω G ψ ξG)
    (hH : HasVariationalDerivOn Ω H ψ ξH)
    (htF : IsTestVariation Ω ξF) (htG : IsTestVariation Ω ξG) (htH : IsTestVariation Ω ξH)
    (hsymF : ∀ u w : PhaseSpace, l2Pairing Ω u (HF w) = l2Pairing Ω w (HF u))
    (hsymG : ∀ u w : PhaseSpace, l2Pairing Ω u (HG w) = l2Pairing Ω w (HG u))
    (hsymH : ∀ u w : PhaseSpace, l2Pairing Ω u (HH w) = l2Pairing Ω w (HH u))
    (htFG₁ : IsTestVariation Ω (HF (geHamiltonianField ψ ξG)))
    (htFG₂ : IsTestVariation Ω (HG (geHamiltonianField ψ ξF)))
    (htHF₁ : IsTestVariation Ω (HH (geHamiltonianField ψ ξF)))
    (htHF₂ : IsTestVariation Ω (HF (geHamiltonianField ψ ξH)))
    (htGH₁ : IsTestVariation Ω (HG (geHamiltonianField ψ ξH)))
    (htGH₂ : IsTestVariation Ω (HH (geHamiltonianField ψ ξG)))
    (hFG : HasVariationalDerivOn Ω (gePoissonBracket Ω F G) ψ
      (-lieTestBracket ξF ξG + HF (geHamiltonianField ψ ξG) - HG (geHamiltonianField ψ ξF)))
    (hHF : HasVariationalDerivOn Ω (gePoissonBracket Ω H F) ψ
      (-lieTestBracket ξH ξF + HH (geHamiltonianField ψ ξF) - HF (geHamiltonianField ψ ξH)))
    (hGH : HasVariationalDerivOn Ω (gePoissonBracket Ω G H) ψ
      (-lieTestBracket ξG ξH + HG (geHamiltonianField ψ ξH) - HH (geHamiltonianField ψ ξG))) :
    gePoissonBracket Ω (gePoissonBracket Ω F G) H ψ +
      gePoissonBracket Ω (gePoissonBracket Ω H F) G ψ +
      gePoissonBracket Ω (gePoissonBracket Ω G H) F ψ = 0 := by
  let XF := geHamiltonianField ψ ξF
  let XG := geHamiltonianField ψ ξG
  let XH := geHamiltonianField ψ ξH
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hψ1, hψ2, hψ3, hψ4⟩
  have hψ_cont : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hψ1.continuousOn, hψ2.continuousOn, hψ3.continuousOn, hψ4.continuousOn⟩
  have expand_one : ∀ {P Q : PhaseSpace → ℝ} {ξA ξB ξC dA dB : PhaseSpace},
      HasVariationalDerivOn Ω Q ψ ξC → IsTestVariation Ω ξA → IsTestVariation Ω ξB →
      IsTestVariation Ω ξC → IsTestVariation Ω dA → IsTestVariation Ω dB →
      HasVariationalDerivOn Ω P ψ (-lieTestBracket ξA ξB + dA - dB) →
      gePoissonBracket Ω P Q ψ =
        l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξA ξB) ξC) +
          l2Pairing Ω (geHamiltonianField ψ ξC) dA -
          l2Pairing Ω (geHamiltonianField ψ ξC) dB := by
    intro P Q ξA ξB ξC dA dB hQ tA tB tC tdA tdB hP
    have tAB := isTestVariation_lieTestBracket tA tB
    have tNegAB := isTestVariation_smul (-1 : ℝ) tAB
    have tNegdB := isTestVariation_smul (-1 : ℝ) tdB
    have hsC := isTestVariation_smoothPhaseFieldOn 1 (S := Ω) tC
    have hXC := continuousPhaseFieldOn_geHamiltonianField hΩ hψ hsC
    have htestP := isTestVariation_sub (isTestVariation_add (isTestVariation_neg tAB) tdA) tdB
    have hdecomp : -lieTestBracket ξA ξB + dA - dB =
        ((-1 : ℝ) • lieTestBracket ξA ξB + dA) + (-1 : ℝ) • dB := by simp [sub_eq_add_neg]
    rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hP hQ,
      geBracketFromDerivs_eq_l2Pairing hΩ hψ hsC htestP, hdecomp,
      l2Pairing_add_right hΩ hXC (isTestVariation_add tNegAB tdA) tNegdB,
      l2Pairing_add_right hΩ hXC tNegAB tdA, l2Pairing_smul_right, l2Pairing_smul_right,
      ← geBracketFromDerivs_eq_l2Pairing hΩ hψ hsC tAB, geBracketFromDerivs_eq_neg_l2Pairing]
    ring
  rw [expand_one hH htF htG htH htFG₁ htFG₂ hFG,
    expand_one hG htH htF htG htHF₁ htHF₂ hHF,
    expand_one hF htG htH htF htGH₁ htGH₂ hGH]
  have t1 := isTestVariation_lieTestBracket (isTestVariation_lieTestBracket htF htG) htH
  have t2 := isTestVariation_lieTestBracket (isTestVariation_lieTestBracket htH htF) htG
  have t3 := isTestVariation_lieTestBracket (isTestVariation_lieTestBracket htG htH) htF
  have hjac : l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξF ξG) ξH) +
      l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξH ξF) ξG) +
      l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξG ξH) ξF) = 0 := by
    rw [← l2Pairing_add_right hΩ hψ_cont t1 t2,
      ← l2Pairing_add_right hΩ hψ_cont (isTestVariation_add t1 t2) t3,
      lieTestBracket_jacobi (isTestVariation_smoothPhaseFieldOn 2 htF)
        (isTestVariation_smoothPhaseFieldOn 2 htG)
        (isTestVariation_smoothPhaseFieldOn 2 htH),
      l2Pairing_zero_right]
  change l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξF ξG) ξH) +
      l2Pairing Ω XH (HF XG) - l2Pairing Ω XH (HG XF) +
    (l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξH ξF) ξG) +
      l2Pairing Ω XG (HH XF) - l2Pairing Ω XG (HF XH)) +
    (l2Pairing Ω ψ (lieTestBracket (lieTestBracket ξG ξH) ξF) +
      l2Pairing Ω XF (HG XH) - l2Pairing Ω XF (HH XG)) = 0
  linarith [hjac, hsymF XH XG, hsymG XH XF, hsymH XG XF]

/-! ### 3. Test-Variation Lie Algebra and Polynomial Lie–Poisson Realization -/

/-- `ℝ`-submodule of smooth compactly supported test variations in `Ω`, carrying the opposite
semidirect-product Lie bracket `⁅ξ, η⁆ = -lieTestBracket ξ η`. -/
def TestLieAlgebra (Ω : Set Space3) : Submodule ℝ PhaseSpace where
  carrier := { ξ : PhaseSpace | IsTestVariation Ω ξ }
  zero_mem' := isTestVariation_zero Ω
  add_mem' hξ hη := isTestVariation_add hξ hη
  smul_mem' c _ hξ := isTestVariation_smul c hξ

theorem testLieAlgebra_def (Ω : Set Space3) :
    (TestLieAlgebra Ω : Set PhaseSpace) = { ξ : PhaseSpace | IsTestVariation Ω ξ } := by rfl

@[simp, grind =]
theorem mem_testLieAlgebra_iff (Ω : Set Space3) (ξ : PhaseSpace) :
    ξ ∈ TestLieAlgebra Ω ↔ IsTestVariation Ω ξ := Iff.rfl

/-- Bracket `⁅ξ, η⁆ = -lieTestBracket ξ η` on `TestLieAlgebra Ω`. -/
instance instBracketTestLieAlgebra (Ω : Set Space3) :
    Bracket ↥(TestLieAlgebra Ω) ↥(TestLieAlgebra Ω) where
  bracket ξ η :=
    ⟨-lieTestBracket ξ.1 η.1,
      (mem_testLieAlgebra_iff Ω _).mpr
        (isTestVariation_neg
          (isTestVariation_lieTestBracket ((mem_testLieAlgebra_iff Ω ξ.1).mp ξ.2)
            ((mem_testLieAlgebra_iff Ω η.1).mp η.2)))⟩

@[simp, grind =]
theorem coe_lie_testLieAlgebra {Ω : Set Space3} (ξ η : ↥(TestLieAlgebra Ω)) :
    ((⁅ξ, η⁆ : ↥(TestLieAlgebra Ω)) : PhaseSpace) = -lieTestBracket ξ.1 η.1 := rfl

private lemma lieTestBracket_add_left_test {Ω : Set Space3} (ξ₁ ξ₂ η : ↥(TestLieAlgebra Ω)) :
    lieTestBracket (ξ₁.1 + ξ₂.1) η.1 = lieTestBracket ξ₁.1 η.1 + lieTestBracket ξ₂.1 η.1 := by
  rcases (isTestVariation_iff Ω ξ₁.1).mp ((mem_testLieAlgebra_iff Ω ξ₁.1).mp ξ₁.2) with
    ⟨d11, d12, d13, d14, _⟩
  rcases (isTestVariation_iff Ω ξ₂.1).mp ((mem_testLieAlgebra_iff Ω ξ₂.1).mp ξ₂.2) with
    ⟨d21, d22, d23, d24, _⟩
  have hsc : ∀ {f₁ f₂ g : Space3 → ℝ} {x : Space3},
      DifferentiableAt ℝ f₁ x → DifferentiableAt ℝ f₂ x →
      ⟪ξ₁.1.1 x + ξ₂.1.1 x, ∇ g x⟫ - ⟪η.1.1 x, ∇ (f₁ + f₂) x⟫ =
        (⟪ξ₁.1.1 x, ∇ g x⟫ - ⟪η.1.1 x, ∇ f₁ x⟫) +
          (⟪ξ₂.1.1 x, ∇ g x⟫ - ⟪η.1.1 x, ∇ f₂ x⟫) := by
    intro f₁ f₂ g x hf₁ hf₂
    rw [gradient_add_of_diff hf₁ hf₂, inner_add_left, inner_add_right]; ring
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)))
  · have hfd := ((d11.differentiable (by simp) x).hasFDerivAt.add
      (d21.differentiable (by simp) x).hasFDerivAt).fderiv
    simp only [lieTestBracket_fst, Prod.fst_add, Pi.add_apply, map_add, hfd, add_apply]; abel
  · simp only [lieTestBracket_snd_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    exact hsc (d12.differentiable (by simp) x) (d22.differentiable (by simp) x)
  · simp only [lieTestBracket_snd_snd_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    exact hsc (d13.differentiable (by simp) x) (d23.differentiable (by simp) x)
  · simp only [lieTestBracket_snd_snd_snd, Prod.snd_add, Pi.add_apply]
    exact hsc (d14.differentiable (by simp) x) (d24.differentiable (by simp) x)

private lemma lieTestBracket_smul_left_test {Ω : Set Space3} (c : ℝ)
    (ξ η : ↥(TestLieAlgebra Ω)) :
    lieTestBracket (c • ξ.1) η.1 = c • lieTestBracket ξ.1 η.1 := by
  rcases (isTestVariation_iff Ω ξ.1).mp ((mem_testLieAlgebra_iff Ω ξ.1).mp ξ.2) with
    ⟨d1, _, _, _, _⟩
  have hsc : ∀ (f g : Space3 → ℝ) (x : Space3),
      ⟪c • ξ.1.1 x, ∇ g x⟫ - ⟪η.1.1 x, ∇ (c • f) x⟫ =
        c * (⟪ξ.1.1 x, ∇ g x⟫ - ⟪η.1.1 x, ∇ f x⟫) := fun f g x ↦ by
    rw [gradient_const_smul, real_inner_smul_left, real_inner_smul_right]; ring
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)))
  · have hfd := ((d1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
    simp only [lieTestBracket_fst, Prod.smul_fst, Pi.smul_apply, map_smul, hfd, smul_apply,
      smul_sub]
  · simp only [lieTestBracket_snd_fst, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    exact hsc ξ.1.2.1 η.1.2.1 x
  · simp only [lieTestBracket_snd_snd_fst, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
      smul_eq_mul]
    exact hsc ξ.1.2.2.1 η.1.2.2.1 x
  · simp only [lieTestBracket_snd_snd_snd, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    exact hsc ξ.1.2.2.2 η.1.2.2.2 x

/-- `LieRing` instance on `TestLieAlgebra Ω` via `lieTestBracket_jacobi`. -/
instance instLieRingTestLieAlgebra (Ω : Set Space3) : LieRing ↥(TestLieAlgebra Ω) where
  add_lie x y z := Subtype.ext (by
    simp only [coe_lie_testLieAlgebra]
    change -lieTestBracket (x.1 + y.1) z.1 = -lieTestBracket x.1 z.1 + -lieTestBracket y.1 z.1
    rw [lieTestBracket_add_left_test x y z, neg_add])
  lie_add x y z := Subtype.ext (by
    simp only [coe_lie_testLieAlgebra]
    change -lieTestBracket x.1 (y.1 + z.1) = -lieTestBracket x.1 y.1 + -lieTestBracket x.1 z.1
    rw [lieTestBracket_skew x.1 (y.1 + z.1), lieTestBracket_add_left_test y z x,
      lieTestBracket_skew y.1 x.1, lieTestBracket_skew z.1 x.1]
    abel)
  lie_self x := Subtype.ext (by simp [coe_lie_testLieAlgebra])
  leibniz_lie x y z := Subtype.ext (by
    have hx := (mem_testLieAlgebra_iff Ω x.1).mp x.2
    have hy := (mem_testLieAlgebra_iff Ω y.1).mp y.2
    have hz := (mem_testLieAlgebra_iff Ω z.1).mp z.2
    have hneg_l : ∀ a b c : ↥(TestLieAlgebra Ω),
        lieTestBracket (-lieTestBracket a.1 b.1) c.1 =
          -lieTestBracket (lieTestBracket a.1 b.1) c.1 := fun a b c ↦ by
      simpa using lieTestBracket_smul_left_test (-1)
        ⟨lieTestBracket a.1 b.1, (mem_testLieAlgebra_iff Ω _).mpr
          (isTestVariation_lieTestBracket ((mem_testLieAlgebra_iff Ω a.1).mp a.2)
            ((mem_testLieAlgebra_iff Ω b.1).mp b.2))⟩ c
    simp only [coe_lie_testLieAlgebra]
    change -lieTestBracket x.1 (-lieTestBracket y.1 z.1) =
      -lieTestBracket (-lieTestBracket x.1 y.1) z.1 +
        -lieTestBracket y.1 (-lieTestBracket x.1 z.1)
    rw [lieTestBracket_skew x.1 (-lieTestBracket y.1 z.1), hneg_l y z x, hneg_l x y z,
      lieTestBracket_skew y.1 (-lieTestBracket x.1 z.1), lieTestBracket_skew x.1 z.1]
    simp only [neg_neg]
    have hj := lieTestBracket_jacobi (isTestVariation_smoothPhaseFieldOn 2 hx)
      (isTestVariation_smoothPhaseFieldOn 2 hy) (isTestVariation_smoothPhaseFieldOn 2 hz)
    calc
      -lieTestBracket (lieTestBracket y.1 z.1) x.1 =
          lieTestBracket (lieTestBracket x.1 y.1) z.1 +
            lieTestBracket (lieTestBracket z.1 x.1) y.1 -
          (lieTestBracket (lieTestBracket x.1 y.1) z.1 +
            lieTestBracket (lieTestBracket z.1 x.1) y.1 +
            lieTestBracket (lieTestBracket y.1 z.1) x.1) := by abel
      _ = lieTestBracket (lieTestBracket x.1 y.1) z.1 +
            lieTestBracket (lieTestBracket z.1 x.1) y.1 := by rw [hj, sub_zero])

/-- `LieAlgebra ℝ` instance on `TestLieAlgebra Ω`. -/
instance instLieAlgebraTestLieAlgebra (Ω : Set Space3) :
    LieAlgebra ℝ ↥(TestLieAlgebra Ω) where
  lie_smul c x y := Subtype.ext (by
    simp only [coe_lie_testLieAlgebra]
    change -lieTestBracket x.1 (c • y.1) = c • -lieTestBracket x.1 y.1
    rw [lieTestBracket_skew x.1 (c • y.1), lieTestBracket_smul_left_test c y x,
      lieTestBracket_skew y.1 x.1]
    simp)

/-- Continuous fluid states on `Ω` forming the domain of polynomial test observables. -/
abbrev ContPhaseSpace (Ω : Set Space3) : Type :=
  { ψ : PhaseSpace // ContinuousPhaseFieldOn Ω ψ }

/-- Evaluation `AlgHom` realizing elements of `SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)` as
polynomial observables on `ContPhaseSpace Ω`. -/
def geObservableEval {Ω : Set Space3} (hΩ : IsOpen Ω) :
    SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω) →ₐ[ℝ] (ContPhaseSpace Ω → ℝ) :=
  SymmetricAlgebra.lift
    { toFun := fun ξ ψ ↦ l2Pairing Ω ψ.1 ξ.1
      map_add' := fun ξ η ↦ funext fun ψ ↦
        l2Pairing_add_right hΩ ψ.2 ((mem_testLieAlgebra_iff Ω ξ.1).mp ξ.2)
          ((mem_testLieAlgebra_iff Ω η.1).mp η.2)
      map_smul' := fun c ξ ↦ funext fun ψ ↦ l2Pairing_smul_right Ω c ψ.1 ξ.1 }

theorem geObservableEval_def {Ω : Set Space3} (hΩ : IsOpen Ω) :
    geObservableEval hΩ =
      SymmetricAlgebra.lift
        { toFun := fun ξ ψ ↦ l2Pairing Ω ψ.1 ξ.1
          map_add' := fun ξ η ↦ funext fun ψ ↦
            l2Pairing_add_right hΩ ψ.2 ((mem_testLieAlgebra_iff Ω ξ.1).mp ξ.2)
              ((mem_testLieAlgebra_iff Ω η.1).mp η.2)
          map_smul' := fun c ξ ↦ funext fun ψ ↦ l2Pairing_smul_right Ω c ψ.1 ξ.1 } := by rfl

@[simp, grind =]
theorem geObservableEval_ι {Ω : Set Space3} (hΩ : IsOpen Ω) (ξ : ↥(TestLieAlgebra Ω))
    (ψ : ContPhaseSpace Ω) :
    geObservableEval hΩ (SymmetricAlgebra.ι ℝ ↥(TestLieAlgebra Ω) ξ) ψ =
      l2Pairing Ω ψ.1 ξ.1 := by
  rw [geObservableEval_def, SymmetricAlgebra.lift_ι_apply]; rfl

/-- Variational derivative `HasVariationalDerivOn Ω (fun φ ↦ l2Pairing Ω φ δψ) ψ δψ` of a linear
observable generated by a test field `δψ` at a continuous state `ψ`. -/
theorem hasVariationalDerivOn_l2Pairing {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ δψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hδ : IsTestVariation Ω δψ) :
    HasVariationalDerivOn Ω (fun φ ↦ l2Pairing Ω φ δψ) ψ δψ := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  rw [hasVariationalDerivOn_iff]
  refine ⟨(continuousPhaseFieldOn_iff Ω δψ).mpr
    ⟨hd1.continuous.continuousOn, hd2.continuous.continuousOn,
      hd3.continuous.continuousOn, hd4.continuous.continuousOn⟩, fun η hη ↦ ?_⟩
  rcases (isTestVariation_iff Ω η).mp hη with ⟨he1, he2, he3, he4, _⟩
  have hlin : (fun ε : ℝ ↦ l2Pairing Ω (ψ + ε • η) δψ) =
      fun ε ↦ l2Pairing Ω ψ δψ + ε * l2Pairing Ω δψ η := by
    ext ε
    have hε_cont : ContinuousPhaseFieldOn Ω (ε • η) :=
      (continuousPhaseFieldOn_iff Ω (ε • η)).mpr
        ⟨he1.continuous.continuousOn.const_smul ε, he2.continuous.continuousOn.const_smul ε,
          he3.continuous.continuousOn.const_smul ε, he4.continuous.continuousOn.const_smul ε⟩
    rw [l2Pairing_add_left hΩ hψ hε_cont hδ, l2Pairing_smul_left, l2Pairing_comm Ω η δψ]
  rw [hlin]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (l2Pairing Ω δψ η) |>.const_add (l2Pairing Ω ψ δψ)

/-- Canonical extension of an observable on `ContPhaseSpace Ω` to `PhaseSpace` (defaulting to `0`
outside `ContinuousPhaseFieldOn Ω`). -/
def extendContObservable (Ω : Set Space3) (f : ContPhaseSpace Ω → ℝ) (ψ : PhaseSpace) : ℝ :=
  by classical exact if h : ContinuousPhaseFieldOn Ω ψ then f ⟨ψ, h⟩ else 0

theorem extendContObservable_def (Ω : Set Space3) (f : ContPhaseSpace Ω → ℝ) (ψ : PhaseSpace) :
    extendContObservable Ω f ψ =
      by classical exact if h : ContinuousPhaseFieldOn Ω ψ then f ⟨ψ, h⟩ else 0 := by rfl

@[simp, grind =]
theorem extendContObservable_of_cont {Ω : Set Space3} (f : ContPhaseSpace Ω → ℝ)
    (ψ : ContPhaseSpace Ω) : extendContObservable Ω f ψ.1 = f ψ := by
  simp only [extendContObservable_def, ψ.2, ↓reduceDIte]

private lemma integrableOn_geBracketDensity_test {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ ξ η : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ)
    (hξ : IsTestVariation Ω ξ) (hη : IsTestVariation Ω η) :
    IntegrableOn (geBracketDensity ψ ξ η) Ω volume := by
  have heq : geBracketDensity ψ ξ η = fun x ↦
      -(⟪ψ.1 x, (lieTestBracket ξ η).1 x⟫ + ψ.2.1 x * (lieTestBracket ξ η).2.1 x +
        ψ.2.2.1 x * (lieTestBracket ξ η).2.2.1 x +
        ψ.2.2.2 x * (lieTestBracket ξ η).2.2.2 x) := by
    ext x
    simp only [geBracketDensity_apply, lieTestBracket_fst, lieTestBracket_snd_fst,
      lieTestBracket_snd_snd_fst, lieTestBracket_snd_snd_snd]; ring
  rw [heq]
  exact (integrableOn_l2Pairing_integrand hΩ hψ (isTestVariation_lieTestBracket hξ hη)).neg

private lemma continuousPhaseFieldOn_add_smul_test {Ω : Set Space3} (ψ : ContPhaseSpace Ω)
    (ε : ℝ) {δψ : PhaseSpace} (hδ : IsTestVariation Ω δψ) :
    ContinuousPhaseFieldOn Ω (ψ.1 + ε • δψ) := by
  rcases (continuousPhaseFieldOn_iff Ω ψ.1).mp ψ.2 with ⟨c1, c2, c3, c4⟩
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨d1, d2, d3, d4, _⟩
  exact (continuousPhaseFieldOn_iff Ω (ψ.1 + ε • δψ)).mpr
    ⟨c1.add (d1.continuous.continuousOn.const_smul ε),
     c2.add (d2.continuous.continuousOn.const_smul ε),
     c3.add (d3.continuous.continuousOn.const_smul ε),
     c4.add (d4.continuous.continuousOn.const_smul ε)⟩

private lemma hasVariationalDerivOn_congr_contPhaseSpace {Ω : Set Space3}
    {F₁ F₂ : PhaseSpace → ℝ} (hF : ∀ φ : ContPhaseSpace Ω, F₁ φ.1 = F₂ φ.1)
    (ψ : ContPhaseSpace Ω) {ξ : PhaseSpace}
    (h₁ : HasVariationalDerivOn Ω F₁ ψ.1 ξ) :
    HasVariationalDerivOn Ω F₂ ψ.1 ξ := by
  rw [hasVariationalDerivOn_iff] at h₁ ⊢
  refine ⟨h₁.1, fun δψ hδ ↦ ?_⟩
  have heq : (fun ε : ℝ ↦ F₂ (ψ.1 + ε • δψ)) = fun ε : ℝ ↦ F₁ (ψ.1 + ε • δψ) :=
    funext fun ε ↦ (hF ⟨ψ.1 + ε • δψ, continuousPhaseFieldOn_add_smul_test ψ ε hδ⟩).symm
  rw [heq]; exact h₁.2 δψ hδ

private lemma gePoissonBracket_congr_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F₁ F₂ G : PhaseSpace → ℝ} {ξF ξG : PhaseSpace} (ψ : ContPhaseSpace Ω)
    (hF : ∀ φ : ContPhaseSpace Ω, F₁ φ.1 = F₂ φ.1)
    (hdF : HasVariationalDerivOn Ω F₁ ψ.1 ξF) (hdG : HasVariationalDerivOn Ω G ψ.1 ξG) :
    gePoissonBracket Ω F₂ G ψ.1 = gePoissonBracket Ω F₁ G ψ.1 := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hdF hdG,
    gePoissonBracket_eq_of_hasVariationalDerivOn hΩ
      (hasVariationalDerivOn_congr_contPhaseSpace hF ψ hdF) hdG]

private lemma hasVariationalDerivOn_geObservable_algebraMap {Ω : Set Space3} (hΩ : IsOpen Ω)
    (ψ : ContPhaseSpace Ω) (r : ℝ) :
    HasVariationalDerivOn Ω
      (extendContObservable Ω (geObservableEval hΩ (algebraMap ℝ _ r))) ψ.1 0 :=
  hasVariationalDerivOn_congr_contPhaseSpace
    (fun φ ↦ by rw [extendContObservable_of_cont, AlgHom.commutes]; rfl) ψ
    (HasVariationalDerivOn.const Ω r ψ.1)

private lemma hasVariationalDerivOn_geObservable_ι {Ω : Set Space3} (hΩ : IsOpen Ω)
    (ψ : ContPhaseSpace Ω) (ζ : ↥(TestLieAlgebra Ω)) :
    HasVariationalDerivOn Ω
      (extendContObservable Ω (geObservableEval hΩ (SymmetricAlgebra.ι ℝ _ ζ))) ψ.1 ζ.1 :=
  hasVariationalDerivOn_congr_contPhaseSpace
    (fun φ ↦ by rw [extendContObservable_of_cont, geObservableEval_ι]) ψ
    (hasVariationalDerivOn_l2Pairing hΩ ψ.2 ((mem_testLieAlgebra_iff Ω ζ.1).mp ζ.2))

/-- Every polynomial observable `P : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)` admits a smooth
compactly supported variational derivative in `TestLieAlgebra Ω` at any continuous fluid state
`ψ : ContPhaseSpace Ω`. -/
theorem exists_hasVariationalDerivOn_geObservableEval {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω) :
    ∃ ξP : ↥(TestLieAlgebra Ω),
      HasVariationalDerivOn Ω (extendContObservable Ω (geObservableEval hΩ P)) ψ.1 ξP.1 := by
  induction P using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨0, hasVariationalDerivOn_geObservable_algebraMap hΩ ψ r⟩
  | ι ξ => exact ⟨ξ, hasVariationalDerivOn_geObservable_ι hΩ ψ ξ⟩
  | mul P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ξ₁, h₁⟩; rcases ih₂ with ⟨ξ₂, h₂⟩
    refine ⟨geObservableEval hΩ P₂ ψ • ξ₁ + geObservableEval hΩ P₁ ψ • ξ₂, ?_⟩
    have hmul := h₁.mul hΩ h₂
    rw [extendContObservable_of_cont _ ψ, extendContObservable_of_cont _ ψ] at hmul
    exact hasVariationalDerivOn_congr_contPhaseSpace
      (fun φ ↦ by simp [extendContObservable_of_cont]) ψ hmul
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ξ₁, h₁⟩; rcases ih₂ with ⟨ξ₂, h₂⟩
    exact ⟨ξ₁ + ξ₂, hasVariationalDerivOn_congr_contPhaseSpace
      (fun φ ↦ by simp [extendContObservable_of_cont]) ψ (h₁.add hΩ h₂)⟩

private lemma gePoissonBracket_geObservable_mul_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P₁ P₂ Q : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω)
    (ih₁ : gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₁))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q) ψ)
    (ih₂ : gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₂))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₂ Q) ψ) :
    gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ (P₁ * P₂)))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) (P₁ * P₂) Q) ψ := by
  obtain ⟨ξP₁, hP₁⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ P₁ ψ
  obtain ⟨ξP₂, hP₂⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ P₂ ψ
  obtain ⟨ξQ, hQ⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ Q ψ
  have htP₁ := (mem_testLieAlgebra_iff Ω ξP₁.1).mp ξP₁.2
  have htP₂ := (mem_testLieAlgebra_iff Ω ξP₂.1).mp ξP₂.2
  have htQ := (mem_testLieAlgebra_iff Ω ξQ.1).mp ξQ.2
  have hcongr : ∀ φ : ContPhaseSpace Ω,
      extendContObservable Ω (geObservableEval hΩ P₁) φ.1 *
          extendContObservable Ω (geObservableEval hΩ P₂) φ.1 =
        extendContObservable Ω (geObservableEval hΩ (P₁ * P₂)) φ.1 := fun φ ↦ by
    simp only [extendContObservable_of_cont, map_mul, Pi.mul_apply]
  have hstep1 :
      gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ (P₁ * P₂)))
          (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
        gePoissonBracket Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P₁) φ *
            extendContObservable Ω (geObservableEval hΩ P₂) φ)
          (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 :=
    gePoissonBracket_congr_left hΩ ψ hcongr (hP₁.mul hΩ hP₂) hQ
  have hstep2 :
      gePoissonBracket Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P₁) φ *
            extendContObservable Ω (geObservableEval hΩ P₂) φ)
          (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
        extendContObservable Ω (geObservableEval hΩ P₁) ψ.1 *
            gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₂))
              (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 +
          extendContObservable Ω (geObservableEval hΩ P₂) ψ.1 *
            gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₁))
              (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 :=
    gePoissonBracket_mul_left hΩ hP₁ hP₂ hQ (isTestVariation_smoothPhaseFieldOn 1 htP₁)
      (isTestVariation_smoothPhaseFieldOn 1 htP₂)
      (integrableOn_geBracketDensity_test hΩ ψ.2 htP₁ htQ)
      (integrableOn_geBracketDensity_test hΩ ψ.2 htP₂ htQ)
  have hrhs : geObservableEval hΩ
      (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) (P₁ * P₂) Q) ψ =
      geObservableEval hΩ P₁ ψ *
          geObservableEval hΩ (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₂ Q) ψ +
        geObservableEval hΩ P₂ ψ *
          geObservableEval hΩ
            (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q) ψ := by
    have hleib :
        SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) (P₁ * P₂) Q =
          P₁ * SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₂ Q +
            SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q * P₂ :=
      (SymmetricAlgebra.isPoissonBracket_liePoissonBracket (R := ℝ)
        (L := ↥(TestLieAlgebra Ω))).leibniz_left P₁ P₂ Q
    rw [hleib, map_add, map_mul, map_mul]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [mul_comm (geObservableEval hΩ
      (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q) ψ)]
  calc
    gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ (P₁ * P₂)))
        (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1
      = gePoissonBracket Ω
          (fun φ ↦ extendContObservable Ω (geObservableEval hΩ P₁) φ *
            extendContObservable Ω (geObservableEval hΩ P₂) φ)
          (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 := hstep1
    _ = extendContObservable Ω (geObservableEval hΩ P₁) ψ.1 *
            gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₂))
              (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 +
          extendContObservable Ω (geObservableEval hΩ P₂) ψ.1 *
            gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₁))
              (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 := hstep2
    _ = geObservableEval hΩ P₁ ψ *
            geObservableEval hΩ
              (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₂ Q) ψ +
          geObservableEval hΩ P₂ ψ *
            geObservableEval hΩ
              (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q) ψ :=
        congrArg₂ (· + ·)
          (congrArg₂ (· * ·) (extendContObservable_of_cont (geObservableEval hΩ P₁) ψ) ih₂)
          (congrArg₂ (· * ·) (extendContObservable_of_cont (geObservableEval hΩ P₂) ψ) ih₁)
    _ = geObservableEval hΩ
          (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) (P₁ * P₂) Q) ψ := hrhs.symm

private lemma gePoissonBracket_geObservable_add_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P₁ P₂ Q : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω)
    (ih₁ : gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₁))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₁ Q) ψ)
    (ih₂ : gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P₂))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P₂ Q) ψ) :
    gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ (P₁ + P₂)))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) (P₁ + P₂) Q) ψ := by
  obtain ⟨ξP₁, hP₁⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ P₁ ψ
  obtain ⟨ξP₂, hP₂⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ P₂ ψ
  obtain ⟨ξQ, hQ⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ Q ψ
  have htP₁ := (mem_testLieAlgebra_iff Ω ξP₁.1).mp ξP₁.2
  have htP₂ := (mem_testLieAlgebra_iff Ω ξP₂.1).mp ξP₂.2
  have htQ := (mem_testLieAlgebra_iff Ω ξQ.1).mp ξQ.2
  have hcongr : ∀ φ : ContPhaseSpace Ω,
      extendContObservable Ω (geObservableEval hΩ P₁) φ.1 +
        extendContObservable Ω (geObservableEval hΩ P₂) φ.1 =
      extendContObservable Ω (geObservableEval hΩ (P₁ + P₂)) φ.1 := fun φ ↦ by
    simp only [extendContObservable_of_cont, map_add, Pi.add_apply]
  rw [gePoissonBracket_congr_left hΩ ψ hcongr (hP₁.add hΩ hP₂) hQ,
    gePoissonBracket_add_left hΩ hP₁ hP₂ hQ (isTestVariation_smoothPhaseFieldOn 1 htP₁)
      (isTestVariation_smoothPhaseFieldOn 1 htP₂)
      (integrableOn_geBracketDensity_test hΩ ψ.2 htP₁ htQ)
      (integrableOn_geBracketDensity_test hΩ ψ.2 htP₂ htQ),
    ih₁, ih₂, LinearMap.map_add₂, map_add, Pi.add_apply]

private lemma gePoissonBracket_geObservable_swap {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P Q : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω)
    (h : gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ Q))
        (extendContObservable Ω (geObservableEval hΩ P)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) Q P) ψ) :
    gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P Q) ψ := by
  rw [gePoissonBracket_skew, h,
    SymmetricAlgebra.isPoissonBracket_liePoissonBracket.skew Q, map_neg, Pi.neg_apply, neg_neg]

/-- The Gibbs–Euler functional Lie–Poisson bracket `gePoissonBracket` on extended polynomial
observables realizes the algebraic Kirillov–Kostant–Souriau bracket
`SymmetricAlgebra.liePoissonBracket` on `SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)`. -/
theorem gePoissonBracket_geObservableEval {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P Q : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω) :
    gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P))
      (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) P Q) ψ := by
  induction P using SymmetricAlgebra.induction with
  | algebraMap r =>
    obtain ⟨_, hQ⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ Q ψ
    rw [SymmetricAlgebra.isPoissonBracket_liePoissonBracket.apply_algebraMap_left r Q, map_zero,
      Pi.zero_apply, gePoissonBracket_eq_of_hasVariationalDerivOn hΩ
        (hasVariationalDerivOn_geObservable_algebraMap hΩ ψ r) hQ]
    simp [geBracketFromDerivs_def, geBracketDensity_apply]
  | ι ξ =>
    have hξ := hasVariationalDerivOn_geObservable_ι hΩ ψ ξ
    induction Q using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [SymmetricAlgebra.isPoissonBracket_liePoissonBracket.apply_algebraMap_right _ r,
        map_zero, Pi.zero_apply, gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hξ
          (hasVariationalDerivOn_geObservable_algebraMap hΩ ψ r)]
      simp [geBracketFromDerivs_def, geBracketDensity_apply]
    | ι η =>
      have hneg : -lieTestBracket ξ.1 η.1 = (-1 : ℝ) • lieTestBracket ξ.1 η.1 := by simp
      rw [SymmetricAlgebra.liePoissonBracket_ι_ι, geObservableEval_ι, coe_lie_testLieAlgebra,
        hneg, gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hξ
          (hasVariationalDerivOn_geObservable_ι hΩ ψ η),
        geBracketFromDerivs_eq_neg_l2Pairing, l2Pairing_smul_right]
      ring
    | mul Q₁ Q₂ ihQ₁ ihQ₂ =>
      exact gePoissonBracket_geObservable_swap hΩ _ _ ψ
        (gePoissonBracket_geObservable_mul_left hΩ Q₁ Q₂ (SymmetricAlgebra.ι ℝ _ ξ) ψ
          (gePoissonBracket_geObservable_swap hΩ _ _ ψ ihQ₁)
          (gePoissonBracket_geObservable_swap hΩ _ _ ψ ihQ₂))
    | add Q₁ Q₂ ihQ₁ ihQ₂ =>
      exact gePoissonBracket_geObservable_swap hΩ _ _ ψ
        (gePoissonBracket_geObservable_add_left hΩ Q₁ Q₂ (SymmetricAlgebra.ι ℝ _ ξ) ψ
          (gePoissonBracket_geObservable_swap hΩ _ _ ψ ihQ₁)
          (gePoissonBracket_geObservable_swap hΩ _ _ ψ ihQ₂))
  | mul P₁ P₂ ihP₁ ihP₂ => exact gePoissonBracket_geObservable_mul_left hΩ P₁ P₂ Q ψ ihP₁ ihP₂
  | add P₁ P₂ ihP₁ ihP₂ => exact gePoissonBracket_geObservable_add_left hΩ P₁ P₂ Q ψ ihP₁ ihP₂

private lemma gePoissonBracket_nested_geObservableEval {Ω : Set Space3} (hΩ : IsOpen Ω)
    (A₁ A₂ A₃ : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω) :
    gePoissonBracket Ω
        (gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ A₁))
          (extendContObservable Ω (geObservableEval hΩ A₂)))
        (extendContObservable Ω (geObservableEval hΩ A₃)) ψ.1 =
      geObservableEval hΩ
        (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
          (SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω) A₁ A₂) A₃) ψ := by
  let B := SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
  obtain ⟨_, h₁₂⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ (B A₁ A₂) ψ
  obtain ⟨_, h₃⟩ := exists_hasVariationalDerivOn_geObservableEval hΩ A₃ ψ
  rw [gePoissonBracket_congr_left hΩ ψ (fun φ ↦ by
      rw [extendContObservable_of_cont, gePoissonBracket_geObservableEval]) h₁₂ h₃,
    gePoissonBracket_geObservableEval]

/-- Unconditional functional Jacobi identity `{{F, G}, H} + {{H, F}, G} + {{G, H}, F} = 0` for
`gePoissonBracket` on all polynomial observables `SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)` at any
continuous fluid state `ψ : ContPhaseSpace Ω`. -/
theorem gePoissonBracket_jacobi_geObservableEval {Ω : Set Space3} (hΩ : IsOpen Ω)
    (P Q R : SymmetricAlgebra ℝ ↥(TestLieAlgebra Ω)) (ψ : ContPhaseSpace Ω) :
    gePoissonBracket Ω
        (gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ P))
          (extendContObservable Ω (geObservableEval hΩ Q)))
        (extendContObservable Ω (geObservableEval hΩ R)) ψ.1 +
      gePoissonBracket Ω
        (gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ R))
          (extendContObservable Ω (geObservableEval hΩ P)))
        (extendContObservable Ω (geObservableEval hΩ Q)) ψ.1 +
      gePoissonBracket Ω
        (gePoissonBracket Ω (extendContObservable Ω (geObservableEval hΩ Q))
          (extendContObservable Ω (geObservableEval hΩ R)))
        (extendContObservable Ω (geObservableEval hΩ P)) ψ.1 = 0 := by
  let B := SymmetricAlgebra.liePoissonBracket ℝ ↥(TestLieAlgebra Ω)
  have hB : B.IsPoissonBracket := SymmetricAlgebra.isPoissonBracket_liePoissonBracket
  rw [gePoissonBracket_nested_geObservableEval hΩ P Q R ψ,
    gePoissonBracket_nested_geObservableEval hΩ R P Q ψ,
    gePoissonBracket_nested_geObservableEval hΩ Q R P ψ,
    hB.skew (B P Q) R, hB.skew (B R P) Q, hB.skew (B Q R) P]
  have hcyc : -(B R (B P Q)) + -(B Q (B R P)) + -(B P (B Q R)) = 0 := by
    calc -(B R (B P Q)) + -(B Q (B R P)) + -(B P (B Q R)) =
          -(B P (B Q R) + B Q (B R P) + B R (B P Q)) := by abel
      _ = 0 := by rw [hB.jacobi P Q R, neg_zero]
  simpa only [map_add, map_neg, map_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] using
    congr_arg (fun S ↦ geObservableEval hΩ S ψ) hcyc

end

end Papers.arxiv_2402_11116
