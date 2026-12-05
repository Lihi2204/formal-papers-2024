module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2407_02134.FFCMIsAndMRF
public import Papers.arxiv_2407_02134.ProbabilisticStability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications: Second Law of Thermodynamics and Diffusion Models ELBO

Formalization of Sections 5.4 and 5.5 (`thm:second_law`, `cor:second_law_thermo`,
`pro:evidence_lower_bound`) of Leon Lang, Clélia de Mulatier, Rick Quax, and Patrick Forré,
*Abstract Markov Random Fields* (`arXiv:2407.02134v1`, DOI `10.46298/compositionality-8-1`),
proved under standard Lean axioms.

## Main declarations

- `physicsProp`, `physicsProp_def`, `physicsProp_iff`, `isStableProp_physicsProp`.
- `second_law_kl_atoms`, `klFun_restrict_step_eq`, `klFun_antitone_of_physicsProp`.
- `entropy_mono_of_doublyStochastic`, `DiffusionSpace`, `diffX`, `diffZ`, `diffChain`.
- `diffusionForwardPMF`, `diffusionForwardPMF_isPMarkovChain`, `diffusionReversePMF`,
  `diffusionReversePMF_isPMarkovChain`, `diffusionElbo`, `diffusionElbo_def`,
  `diffusion_elbo_le_log`, `diffusion_elbo_eq_decomp`, `exists_diffusion_elbo_witness`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `sec:new_kl_section`: `physicsProp`, `isStableProp_physicsProp`.
- `thm:second_law`: `second_law_kl_atoms`.
- `eq:equation_to_quote`: `klFun_restrict_step_eq`, `klFun_antitone_of_physicsProp`.
- `cor:second_law_thermo`: `entropy_mono_of_doublyStochastic`.
- `sec:diffusion_models`: `DiffusionSpace`, `diffX`, `diffZ`, `diffChain`,
  `diffusionForwardPMF`, `diffusionForwardPMF_isPMarkovChain`, `diffusionReversePMF`,
  `diffusionReversePMF_isPMarkovChain`.
- `pro:evidence_lower_bound`: `diffusionElbo`, `diffusion_elbo_le_log`,
  `diffusion_elbo_eq_decomp`, `exists_diffusion_elbo_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section MarkovFactorizationHelpers

private lemma pmf_le_map {Ω E : Type*} (P : PMF Ω) (f : Ω → E) (ω : Ω) :
    P ω ≤ P.map f (f ω) := by
  classical
  rw [PMF.map_apply]
  exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h : (if f ω = f ω then P ω else 0) = P ω) ▸
    le_tsum (fun ω' ↦ if f ω = f ω' then P ω' else 0) ω

private lemma pmf_map_ne_zero {Ω E : Type*} (P : PMF Ω) (f : Ω → E) {ω : Ω}
    (hω : P ω ≠ 0) : P.map f (f ω) ≠ 0 :=
  fun h0 ↦ hω (le_zero_iff.mp ((pmf_le_map P f ω).trans_eq h0))

private lemma restrictedPMFFun_sum_apply {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    {ι : Type*} (s : Finset ι) (f : ι → RestrictedPMFFun Ω r R)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [restrictedPMFFun_zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictedPMFFun_add_apply, ih]

private lemma finsetProd_rvClass_rel {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω)
    (S : Finset (Fin n)) (ω₁ ω₂ : Ω) :
    (finsetProd x S).rel ω₁ ω₂ ↔ ∀ k ∈ S, (x k).rel ω₁ ω₂ := by
  rw [finsetProd_def]
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, rvClass_rel_one]; simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, rvClass_rel_mul]
    simp only [Setoid.inf_def, Finset.mem_insert, forall_eq_or_imp]; exact and_congr Iff.rfl ih

private lemma finsetProd_ofFun_subtype {Ω : Type*} {m : ℕ} {A : Fin m → Type*}
    [∀ k, Finite (A k)] (x : Fin m → RVClass Ω) (f : ∀ k, Ω → A k)
    (hx : ∀ k, x k = RVClass.ofFun (f k)) (p : Fin m → Prop) [DecidablePred p] :
    finsetProd x (Finset.univ.filter p) = RVClass.ofFun (fun ω (k : {k // p k}) ↦ f k.1 ω) := by
  ext ω₁ ω₂
  rw [finsetProd_rvClass_rel, RVClass.ofFun_rel, Setoid.ker_def, funext_iff, Subtype.forall]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall₂_congr fun k _ ↦ ?_; rw [hx k, RVClass.ofFun_rel, Setoid.ker_def]

private def splitAtEquiv {m : ℕ} (A : Fin m → Type*) (i : Fin m) :
    (∀ k : Fin m, A k) ≃
      (∀ k : {k : Fin m // k.val < i.val}, A k.1) × A i ×
        (∀ k : {k : Fin m // i.val < k.val}, A k.1) where
  toFun v := (fun k ↦ v k.1, v i, fun k ↦ v k.1)
  invFun p k :=
    if hlt : k.val < i.val then p.1 ⟨k, hlt⟩
    else if hgt : i.val < k.val then p.2.2 ⟨k, hgt⟩
    else cast (congrArg A (Fin.ext (by omega)).symm) p.2.1
  left_inv v := funext fun k ↦ by
    by_cases hlt : k.val < i.val
    · simp [hlt]
    · by_cases hgt : i.val < k.val
      · simp [hlt, hgt]
      · have heq : k = i := Fin.ext (by omega); subst heq; simp
  right_inv p := by
    rcases p with ⟨u_lt, c, u_gt⟩
    exact Prod.ext (funext fun ⟨k, hk⟩ ↦ by simp [hk])
      (Prod.ext (by simp) (funext fun ⟨k, hk⟩ ↦ by simp [hk, hk.not_gt]))

section SplitFactorSec
universe u_split

private lemma isPMarkovChain_of_splitFactor {Ω : Type*} {m : ℕ} {A : Fin m → Type u_split}
    [∀ k, Finite (A k)] (e : Ω ≃ ∀ k : Fin m, A k) (P : PMF Ω)
    (x : Fin m → RVClass Ω) (hx : ∀ k, x k = RVClass.ofFun (fun ω ↦ e ω k))
    (hfac : ∀ i : Fin m, i.val + 1 < m →
      ∃ (L : (∀ k : {k : Fin m // k.val < i.val}, A k.1) → A i → ℝ≥0∞)
        (R : A i → (∀ k : {k : Fin m // i.val < k.val}, A k.1) → ℝ≥0∞),
        ∀ ω : Ω, P ω = L (fun k ↦ e ω k.1) (e ω i) * R (e ω i) (fun k ↦ e ω k.1)) :
    IsPMarkovChain P x := by
  classical
  have _ : ∀ k, Fintype (A k) := fun k ↦ Fintype.ofFinite (A k)
  have _ : Fintype Ω := Fintype.ofEquiv (∀ k : Fin m, A k) e.symm
  rw [isPMarkovChain_iff_future_past]; intro i hi
  obtain ⟨L, R, hLR⟩ := hfac i hi
  rw [finsetProd_ofFun_subtype x _ hx, finsetProd_ofFun_subtype x _ hx, hx i, pIndep_ofFun_iff]
  intro u_gt u_lt c; let φ := e.trans (splitAtEquiv A i)
  have hsum : ∀ {β : Type u_split}
      (g : (∀ k : {k : Fin m // k.val < i.val}, A k.1) × A i ×
        (∀ k : {k : Fin m // i.val < k.val}, A k.1) → β) (b : β),
      P.map (fun ω ↦ g (φ ω)) b =
        ∑ p1, ∑ p21, ∑ p22, if b = g (p1, p21, p22) then L p1 p21 * R p21 p22 else 0 :=
      fun g b ↦ by
    rw [PMF.map_apply, tsum_fintype]
    refine (Fintype.sum_equiv φ _
      (fun p ↦ if b = g p then L p.1 p.2.1 * R p.2.1 p.2.2 else 0)
      fun ω ↦ by rw [hLR ω]; rfl).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_prod_type]
  have h_all : P.map (fun ω ↦ (((φ ω).2.2, (φ ω).1), (φ ω).2.1)) ((u_gt, u_lt), c) =
      L u_lt c * R c u_gt := by
    rw [hsum (fun p ↦ ((p.2.2, p.1), p.2.1)) ((u_gt, u_lt), c)]; simp only [Prod.mk.injEq]
    rw [Finset.sum_eq_single u_lt, Finset.sum_eq_single c, Finset.sum_eq_single u_gt]
    all_goals first | (simp; done) | (intro _ _ h; simp [h.symm])
  have h_gi : P.map (fun ω ↦ ((φ ω).2.2, (φ ω).2.1)) (u_gt, c) = (∑ p1, L p1 c) * R c u_gt := by
    rw [hsum (fun p ↦ (p.2.2, p.2.1)) (u_gt, c), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ ↦ ?_; simp only [Prod.mk.injEq]
    rw [Finset.sum_eq_single c, Finset.sum_eq_single u_gt]
    all_goals first | (simp; done) | (intro _ _ h; simp [h.symm])
  have h_li : P.map (fun ω ↦ ((φ ω).1, (φ ω).2.1)) (u_lt, c) = L u_lt c * ∑ p22, R c p22 := by
    rw [hsum (fun p ↦ (p.1, p.2.1)) (u_lt, c), Finset.mul_sum]; simp only [Prod.mk.injEq]
    rw [Finset.sum_eq_single u_lt, Finset.sum_eq_single c]
    all_goals first | (simp; done) | (intro _ _ h; simp [h.symm])
  have h_i : P.map (fun ω ↦ (φ ω).2.1) c = (∑ p1, L p1 c) * ∑ p22, R c p22 := by
    rw [hsum (fun p ↦ p.2.1) c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    all_goals first | (simp; done) | (intro _ _ h; simp [h.symm])
  change P.map (fun ω ↦ (((φ ω).2.2, (φ ω).1), (φ ω).2.1)) ((u_gt, u_lt), c) *
      P.map (fun ω ↦ (φ ω).2.1) c =
    P.map (fun ω ↦ ((φ ω).2.2, (φ ω).2.1)) (u_gt, c) *
      P.map (fun ω ↦ ((φ ω).1, (φ ω).2.1)) (u_lt, c)
  rw [h_all, h_gi, h_li, h_i]; ac_rfl

end SplitFactorSec

private lemma isPMarkovChain_of_edgeProd {Ω : Type*} {m : ℕ} {A : Fin (m + 1) → Type*}
    [∀ k, Finite (A k)] (e : Ω ≃ ∀ k : Fin (m + 1), A k) (P : PMF Ω)
    (x : Fin (m + 1) → RVClass Ω) (hx : ∀ k, x k = RVClass.ofFun (fun ω ↦ e ω k))
    (f0 : A 0 → ℝ≥0∞) (flast : A (Fin.last m) → ℝ≥0∞)
    (edge : ∀ t : Fin m, A t.castSucc → A t.succ → ℝ≥0∞)
    (hP : ∀ ω : Ω, P ω =
      f0 (e ω 0) * flast (e ω (Fin.last m)) *
        ∏ t : Fin m, edge t (e ω t.castSucc) (e ω t.succ)) :
    IsPMarkovChain P x := by
  refine isPMarkovChain_of_splitFactor e P x hx fun i _ ↦ ?_
  let valLt (u_lt : ∀ k : {k : Fin (m + 1) // k.val < i.val}, A k.1) (c : A i)
      (k : Fin (m + 1)) (hk : k ≤ i) : A k :=
    if hlt : k.val < i.val then u_lt ⟨k, hlt⟩
    else cast (congrArg A (Fin.ext (by have := Fin.le_def.mp hk; omega)).symm) c
  let valGe (c : A i) (u_gt : ∀ k : {k : Fin (m + 1) // i.val < k.val}, A k.1)
      (k : Fin (m + 1)) (hk : i ≤ k) : A k :=
    if hgt : i.val < k.val then u_gt ⟨k, hgt⟩
    else cast (congrArg A (Fin.ext (by have := Fin.le_def.mp hk; omega))) c
  have hvalLt : ∀ ω (k : Fin (m + 1)) (hk : k ≤ i),
      valLt (fun j ↦ e ω j.1) (e ω i) k hk = e ω k := fun ω k hk ↦ by
    dsimp [valLt]; split_ifs; · rfl
    · obtain rfl : k = i := Fin.ext (by have := Fin.le_def.mp hk; omega); rfl
  have hvalGe : ∀ ω (k : Fin (m + 1)) (hk : i ≤ k),
      valGe (e ω i) (fun j ↦ e ω j.1) k hk = e ω k := fun ω k hk ↦ by
    dsimp [valGe]; split_ifs; · rfl
    · obtain rfl : i = k := Fin.ext (by have := Fin.le_def.mp hk; omega); rfl
  refine ⟨fun u_lt c ↦ f0 (valLt u_lt c 0 (Fin.zero_le i)) *
      ∏ t : Fin m, if h : t.succ ≤ i then
        edge t (valLt u_lt c t.castSucc (t.castSucc_lt_succ.le.trans h))
          (valLt u_lt c t.succ h) else 1,
    fun c u_gt ↦ flast (valGe c u_gt (Fin.last m) (Fin.le_last i)) *
      ∏ t : Fin m, if h : i ≤ t.castSucc then
        edge t (valGe c u_gt t.castSucc h)
          (valGe c u_gt t.succ (h.trans t.castSucc_lt_succ.le)) else 1,
    fun ω ↦ ?_⟩
  dsimp only; rw [hP ω, hvalLt ω 0 (Fin.zero_le i), hvalGe ω (Fin.last m) (Fin.le_last i)]
  have hprod : (∏ t : Fin m, edge t (e ω t.castSucc) (e ω t.succ)) =
      (∏ t : Fin m, if h : t.succ ≤ i then
        edge t (valLt (fun k ↦ e ω k.1) (e ω i) t.castSucc (t.castSucc_lt_succ.le.trans h))
          (valLt (fun k ↦ e ω k.1) (e ω i) t.succ h) else 1) *
      (∏ t : Fin m, if h : i ≤ t.castSucc then
        edge t (valGe (e ω i) (fun k ↦ e ω k.1) t.castSucc h)
          (valGe (e ω i) (fun k ↦ e ω k.1) t.succ (h.trans t.castSucc_lt_succ.le)) else 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases h1 : t.succ ≤ i
    · have h2 : ¬ i ≤ t.castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h1 ⊢; omega
      rw [dite_eq_left h1, dite_eq_right h2, mul_one,
        hvalLt ω t.castSucc (t.castSucc_lt_succ.le.trans h1), hvalLt ω t.succ h1]
    · have h2 : i ≤ t.castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h1 ⊢; omega
      rw [dite_eq_right h1, dite_eq_left h2, one_mul,
        hvalGe ω t.castSucc h2, hvalGe ω t.succ (h2.trans t.castSucc_lt_succ.le)]
  rw [hprod]; ac_rfl

end MarkovFactorizationHelpers

section SecondLaw

/-- Physical-law property on `PMFTuple Ω 1` (`sec:new_kl_section`): `P ≪ Q`, both `P` and `Q`
make `x` a Markov chain, and `P` and `Q` have identical one-step transition laws along `x`. -/
def physicsProp {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (t : PMFTuple Ω 1) : Prop :=
  IsEqualTransitions x t.1 (t.2 0)

/-- Definitional unfolding of `physicsProp`. -/
lemma physicsProp_def {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (t : PMFTuple Ω 1) :
    physicsProp x t = IsEqualTransitions x t.1 (t.2 0) := rfl

/-- Equivalence characterization of `physicsProp`. -/
@[simp, grind =] lemma physicsProp_iff {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω}
    {t : PMFTuple Ω 1} :
    physicsProp x t ↔ IsEqualTransitions x t.1 (t.2 0) := Iff.rfl

private lemma tuple_map_pair_eq_zero_of_fst {Ω E₁ E₂ : Type*} (P : PMF Ω)
    (f : Ω → E₁) (g : Ω → E₂) {a : E₁} (ha : P.map f a = 0) (b : E₂) :
    P.map (fun ω ↦ (f ω, g ω)) (a, b) = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff] at ha ⊢; intro ω; have hω := ha ω
  by_cases hfa : a = f ω
  · simp only [hfa, ↓reduceIte] at hω; simp [hω]
  · simp [show (a, b) ≠ (f ω, g ω) from fun h ↦ hfa (congrArg Prod.fst h)]

private lemma physicsProp_set_eq {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) :
    { t : PMFTuple Ω 1 | physicsProp x t } =
      acSet Ω 1 ∩ { t : PMFTuple Ω 1 | mrfProp (SimpleGraph.pathGraph n) x 1 t } ∩
        ⋂ (i : Fin n) (_ : 1 ≤ i.val)
          (a : Quotient (x ⟨i.val - 1, by omega⟩).rel) (b : Quotient (x i).rel),
          { t : PMFTuple Ω 1 |
            (t.1.map (fun ω ↦ ((x ⟨i.val - 1, by omega⟩).proj ω, (x i).proj ω)) (a, b)).toReal *
              ((t.2 0).map (x ⟨i.val - 1, by omega⟩).proj a).toReal -
            ((t.2 0).map (fun ω ↦ ((x ⟨i.val - 1, by omega⟩).proj ω,
              (x i).proj ω)) (a, b)).toReal *
              (t.1.map (x ⟨i.val - 1, by omega⟩).proj a).toReal = 0 } := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_acSet_iff, mrfProp_iff,
    Fin.forall_fin_one, ← isPMarkovChain_iff_isPMRF, Set.mem_iInter, sub_eq_zero,
    physicsProp_iff, isEqualTransitions_iff]
  have h_cross : ∀ (i : Fin n) (hi : 1 ≤ i.val) (a : Quotient (x ⟨i.val - 1, by omega⟩).rel)
      (b : Quotient (x i).rel) (haP : t.1.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0)
      (haQ : (t.2 0).map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0),
      ((t.1.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haP).map (x i).proj b =
        ((t.2 0).fiberCond (x ⟨i.val - 1, by omega⟩).proj a haQ).map (x i).proj b) ↔
      (t.1.map (fun ω ↦ ((x ⟨i.val - 1, by omega⟩).proj ω, (x i).proj ω)) (a, b)).toReal *
          ((t.2 0).map (x ⟨i.val - 1, by omega⟩).proj a).toReal =
        ((t.2 0).map (fun ω ↦ ((x ⟨i.val - 1, by omega⟩).proj ω, (x i).proj ω)) (a, b)).toReal *
          (t.1.map (x ⟨i.val - 1, by omega⟩).proj a).toReal := by
    intro i _ a b haP haQ; let prev : Fin n := ⟨i.val - 1, by omega⟩
    rw [fiberCond_map_apply, fiberCond_map_apply, ← ENNReal.mul_left_inj (mul_ne_zero haP haQ)
        (ENNReal.mul_ne_top ((t.1.map _).apply_ne_top a) (((t.2 0).map _).apply_ne_top a)),
      ← mul_assoc, mul_comm (t.1.map _ a) ((t.2 0).map _ a), ← mul_assoc,
      ENNReal.div_mul_cancel haP ((t.1.map _).apply_ne_top a), mul_assoc,
      ← mul_assoc _ ((t.2 0).map _ a) (t.1.map _ a),
      ENNReal.div_mul_cancel haQ (((t.2 0).map _).apply_ne_top a), ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  refine ⟨fun ⟨hAC, hP, hQ, htrans⟩ ↦ ⟨⟨hAC, hP, hQ⟩, fun i hi a b ↦ ?_⟩,
      fun ⟨⟨hAC, hP, hQ⟩, hcross⟩ ↦ ⟨hAC, hP, hQ, fun i hi a haP haQ ↦ PMF.ext fun b ↦
        (h_cross i hi a b haP haQ).mpr (hcross i hi a b)⟩⟩
  let prev : Fin n := ⟨i.val - 1, by omega⟩
  by_cases haP : t.1.map (x prev).proj a = 0
  · simp [prev, haP, tuple_map_pair_eq_zero_of_fst t.1 (x prev).proj (x i).proj haP b]
  · exact (h_cross i hi a b haP (hAC.map_ne_zero _ _ haP)).mp
      (congrArg (fun p : PMF _ ↦ p b) (htrans i hi a haP _))

/-- `physicsProp x` is a stable property wrt `x : Fin n → RVClass Ω` (`sec:new_kl_section`). -/
theorem isStableProp_physicsProp {Ω : Type*} [Countable Ω] {n : ℕ} (x : Fin n → RVClass Ω) :
    IsStableProp x 1 (physicsProp x) := by
  let _ := pmfTupleMeasurableSpace Ω 1; refine ⟨?_, fun t ht I q hq ↦ ?_⟩
  · rw [physicsProp_set_eq]
    refine ((measurableSet_acSet Ω 1).inter
      (isStableProp_mrfProp (SimpleGraph.pathGraph n) x 1).measurableSet).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_)
    let prev : Fin n := ⟨i.val - 1, by omega⟩
    exact ((((measurable_pmf_map_eval (fun ω ↦ ((x prev).proj ω, (x i).proj ω)) (a, b)).comp
        (measurable_pmfTuple_fst Ω 1)).mul ((measurable_pmf_map_eval (x prev).proj a).comp
      (measurable_pmfTuple_snd Ω (0 : Fin 1)))).sub (((measurable_pmf_map_eval
        (fun ω ↦ ((x prev).proj ω, (x i).proj ω)) (a, b)).comp
      (measurable_pmfTuple_snd Ω (0 : Fin 1))).mul ((measurable_pmf_map_eval (x prev).proj a).comp
      (measurable_pmfTuple_fst Ω 1)))) (measurableSet_singleton (0 : ℝ))
  · rw [physicsProp_iff] at ht ⊢; simpa only [condTuple_fst, condTuple_snd] using ht.fiberCond I hq

private lemma physicsProp_implies_mrfProp {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω)
    (t : PMFTuple Ω 1) (_ : t ∈ acSet Ω 1) (ht : physicsProp x t) :
    mrfProp (SimpleGraph.pathGraph n) x 1 t := by
  rw [physicsProp_iff, isEqualTransitions_iff] at ht
  rw [mrfProp_iff, Fin.forall_fin_one, ← isPMarkovChain_iff_isPMRF, ← isPMarkovChain_iff_isPMRF]
  exact ⟨ht.2.1, ht.2.2.1⟩

private lemma physicsProp_step_smul_eq_zero {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) (i : Fin n) (hi : 1 ≤ i.val) :
    let hR := isStableProp_physicsProp x
    let _ := restrictedDistribMulAction hR
    (rvSubmonoid_gen x ⟨i.val - 1, by omega⟩) •
        restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i) = 0 := by
  let hR := isStableProp_physicsProp x; let _ := restrictedDistribMulAction hR
  let prev : Fin n := ⟨i.val - 1, by omega⟩; ext t
  change restrictedKernelAction hR (MultiplicativeKernel.avg 1) (rvSubmonoid_gen x prev)
    (restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i)) t = 0
  rw [restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg 1)
      (rvSubmonoid_gen x prev) (restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i))
      (klFun (x i)) rfl t, rvSubmonoid_gen_coe]
  let _ := (x prev).fintypeQuot; let _ := (x i).fintypeQuot
  rw [kernelAction_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : t.1.1.map (x prev).proj a = 0
  · rw [dite_eq_right (not_not.mpr ha)]
  · rw [dite_eq_left ha, klFun_apply]; simp only [condTuple_fst, condTuple_snd]
    rw [t.2.2.2.2.2 i hi a ha (t.2.2.1.map_ne_zero _ _ ha),
      InformationTheory.discreteKLDiv_self, mul_zero]

/-- **Structure of the restricted Kullback–Leibler diagram** (`thm:second_law`):
restricting `klFun` to `physicsProp x` gives a group-valued `huMeasure` vanishing on all
non-interval atoms and on all interval atoms `Finset.Icc i k` with `1 ≤ i.val`. -/
theorem second_law_kl_atoms {Ω : Type*} [Countable Ω] {n : ℕ} (x : Fin n → RVClass Ω) :
    let hR := isStableProp_physicsProp x
    let _ := restrictedDistribMulAction hR
    (∀ p : Atom n, ¬ IsIntervalFinset p.supp →
      huMeasure (restrictFun (x := x) (physicsProp x) klFun) (rvSubmonoid_gen x) {p} = 0) ∧
    (∀ (i k : Fin n) (hik : i ≤ k) (_ : 1 ≤ i.val),
      let p : Atom n := ⟨Finset.Icc i k, ⟨i, Finset.left_mem_Icc.mpr hik⟩⟩
      huMeasure (restrictFun (x := x) (physicsProp x) klFun) (rvSubmonoid_gen x) {p} = 0) := by
  intro hR _
  let F := restrictFun (x := x) (physicsProp x) klFun; let X := rvSubmonoid_gen x
  have hF_cr : IsChainRule F := restrictFun_isChainRule hR klFun_chainRule
  have hidem := isIdempotentElem_rvSubmonoid x
  have hMC : IsSeparoidMarkovChain (fIndep F) X :=
    (isSeparoidMarkovChain_iff_isSeparoidMRF (isSeparoid_fIndep hF_cr hidem) X).mpr
      (isFMRF_restrictFun_klFun (SimpleGraph.pathGraph n) x hR (physicsProp_implies_mrfProp x))
  refine ⟨(isFMarkovChain_iff_non_interval hF_cr hidem X).mp hMC, fun i k hik hi ↦ ?_⟩
  let p : Atom n := ⟨Finset.Icc i k, ⟨i, Finset.left_mem_Icc.mpr hik⟩⟩
  change huMeasure F X {p} = 0
  rw [huMeasure_singleton_atom hF_cr hidem X p, isFMarkovChain_finsetIterCR_eq_endpoints
    hF_cr hidem hMC p.supp (Finset.univ \ p.supp) p.nonempty]
  have hmin : p.supp.min' p.nonempty = i := le_antisymm
    (Finset.min'_le _ _ (Finset.left_mem_Icc.mpr hik))
    (Finset.le_min' p.supp p.nonempty i fun y hy ↦ (Finset.mem_Icc.mp hy).1)
  have hmax : p.supp.max' p.nonempty = k := le_antisymm
    (Finset.max'_le p.supp p.nonempty k fun y hy ↦ (Finset.mem_Icc.mp hy).2)
    (Finset.le_max' _ _ (Finset.right_mem_Icc.mpr hik))
  let prev : Fin n := ⟨i.val - 1, by omega⟩
  have hprev_mem : prev ∈ Finset.univ \ p.supp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp ↦
    by have hle : i.val ≤ prev.val := (Finset.mem_Icc.mp hp).1; dsimp only [prev] at hle; omega⟩
  have hJ_split : finsetProd X (Finset.univ \ p.supp) =
      finsetProd X ((Finset.univ \ p.supp).erase prev) * X prev := by
    conv_lhs =>
      rw [← Finset.insert_erase hprev_mem, finsetProd_insert X (Finset.notMem_erase prev _),
        mul_comm]
  have hstep : X prev • F (X i) = 0 := physicsProp_step_smul_eq_zero x i hi
  rw [hmin, hmax, iterCR_two, hJ_split, smul_sub, mul_smul, hstep, smul_zero, zero_sub,
    neg_eq_zero, ← mul_smul, mul_assoc, mul_comm (X prev) (X k), ← mul_assoc, mul_smul, mul_smul,
    hstep, smul_zero, smul_zero]

private lemma huMeasure_disk_singleton_eq {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (J : Finset (Fin n)) (i : Fin n) :
    huMeasure F X (disk i \ unionDisk J) = finsetProd X J • F (X i) := by
  have h := huMeasure_eq_iterCR hF hidem X J ![{i}]
  have hinter : (⋂ k : Fin 1, unionDisk (![{i}] k)) = disk i := by
    ext p; simp only [Set.mem_iInter, Fin.forall_fin_one, Matrix.cons_val_zero, unionDisk_singleton]
  rwa [hinter, iterCR_zero, Matrix.cons_val_zero, finsetProd_singleton] at h

private lemma huMeasure_disk_eq {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (i : Fin n) :
    huMeasure F X (disk i) = F (X i) := by
  have h := huMeasure_disk_singleton_eq hF hidem X ∅ i
  rwa [unionDisk_empty, Set.sdiff_empty, finsetProd_empty, one_smul] at h

private lemma huMeasure_disk_sdiff_disk_eq {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (j i : Fin n) :
    huMeasure F X (disk i \ disk j) = X j • F (X i) := by
  have h := huMeasure_disk_singleton_eq hF hidem X {j} i
  rwa [unionDisk_singleton, finsetProd_singleton] at h

/-- Monotonicity identity in `RestrictedPMFFun` along `physicsProp x`:
for `i ≤ j`, `KL_P(x i) = KL_P(x j) + (x j) • KL_P(x i)` (`eq:equation_to_quote`). -/
theorem klFun_restrict_step_eq {Ω : Type*} [Countable Ω] {n : ℕ} (x : Fin n → RVClass Ω)
    {i j : Fin n} (hij : i ≤ j) :
    let hR := isStableProp_physicsProp x
    let _ := restrictedDistribMulAction hR
    restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i) =
      restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x j) +
        rvSubmonoid_gen x j • restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i) := by
  intro hR _
  let F := restrictFun (x := x) (physicsProp x) klFun; let X := rvSubmonoid_gen x
  have hF_cr : IsChainRule F := restrictFun_isChainRule hR klFun_chainRule
  have hidem := isIdempotentElem_rvSubmonoid x; have hμ := huMeasure_isGroupValuedMeasure F X
  have hatoms := second_law_kl_atoms x
  have h_diff_zero : huMeasure F X (disk j \ disk i) = 0 := by
    rw [huMeasure_eq_sum_atoms F X (disk j \ disk i)]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := (Set.toFinite (disk j \ disk i)).mem_toFinset.mp hp
    simp only [Set.mem_sdiff, mem_disk_iff] at hp'
    by_cases hint : IsIntervalFinset p.supp
    · let a := p.supp.min' p.nonempty; let b := p.supp.max' p.nonempty
      have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem p.supp p.nonempty)
      have hIcc : p.supp = Finset.Icc a b := (isIntervalFinset_iff_eq_Icc p.nonempty).mp hint
      have ha_pos : 1 ≤ a.val := by
        by_contra hlt; have hai : a ≤ i := Fin.le_def.mpr (by omega)
        exact hp'.2 (hIcc ▸ Finset.mem_Icc.mpr ⟨hai, hij.trans (Finset.le_max' _ _ hp'.1)⟩)
      rw [show p = ⟨Finset.Icc a b, ⟨a, Finset.left_mem_Icc.mpr hab⟩⟩ from Atom.ext hIcc]
      exact hatoms.2 a b hab ha_pos
    · exact hatoms.1 p hint
  have hj_eq : huMeasure F X (disk j) = huMeasure F X (disk j ∩ disk i) := by
    have hs := hμ.sdiff (Set.inter_subset_left : disk j ∩ disk i ⊆ disk j)
    rw [show disk j \ (disk j ∩ disk i) = disk j \ disk i from by ext; simp, h_diff_zero] at hs
    exact sub_eq_zero.mp hs.symm
  have hi_eq : huMeasure F X (disk i) =
      huMeasure F X (disk j ∩ disk i) + huMeasure F X (disk i \ disk j) := by
    have hs := hμ.sdiff (Set.inter_subset_right : disk j ∩ disk i ⊆ disk i)
    rw [show disk i \ (disk j ∩ disk i) = disk i \ disk j from by ext; simp] at hs
    exact eq_add_of_sub_eq' hs.symm
  change F (X i) = F (X j) + X j • F (X i)
  conv_lhs =>
    rw [← huMeasure_disk_eq hF_cr hidem X i, hi_eq, ← hj_eq, huMeasure_disk_eq hF_cr hidem X j,
      huMeasure_disk_sdiff_disk_eq hF_cr hidem X j i]

/-- Kullback–Leibler divergence decreases monotonically along a chain satisfying `physicsProp`. -/
theorem klFun_antitone_of_physicsProp {Ω : Type*} [Countable Ω] {n : ℕ}
    (x : Fin n → RVClass Ω) {t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }}
    (ht : physicsProp x t.1) {i j : Fin n} (hij : i ≤ j) :
    klFun (x j) t ≤ klFun (x i) t := by
  let hR := isStableProp_physicsProp x; let _ := restrictedDistribMulAction hR
  let tR : { u : PMFTuple Ω 1 // u ∈ acSet Ω 1 ∧ physicsProp x u } := ⟨t.1, t.2, ht⟩
  have hstep := congrArg (fun f : RestrictedPMFFun Ω 1 (physicsProp x) ↦ f tR)
    (klFun_restrict_step_eq x hij)
  have hact := restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg 1)
    (rvSubmonoid_gen x j) (restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i))
    (klFun (x i)) rfl tR
  change (rvSubmonoid_gen x j •
    restrictFun (x := x) (physicsProp x) klFun (rvSubmonoid_gen x i)) tR = _ at hact
  rw [restrictedPMFFun_add_apply, restrictFun_apply, restrictFun_apply, hact,
    rvSubmonoid_gen_coe] at hstep
  have hnn : 0 ≤ kernelAction (MultiplicativeKernel.avg 1) (x j) (klFun (x i)) t := by
    let _ := (x j).fintypeQuot; rw [kernelAction_apply]; refine Finset.sum_nonneg fun a _ ↦ ?_
    by_cases ha : t.1.1.map (x j).proj a = 0
    · rw [dite_eq_right (not_not.mpr ha)]
    · rw [dite_eq_left ha]; exact mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg (x i) _)
  change klFun (x i) t = klFun (x j) t +
    kernelAction (MultiplicativeKernel.avg 1) (x j) (klFun (x i)) t at hstep; linarith

section DoublyStochasticChain

private def snocEquiv {E : Type*} (k : ℕ) : (Fin (k + 1) → E) × E ≃ (Fin (k + 2) → E) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last (k + 1)))
  left_inv p := by simp
  right_inv v := Fin.snoc_init_self v

private noncomputable def chainWeight {E : Type*} {k : ℕ}
    (p0 : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (v : Fin (k + 1) → E) : ℝ≥0∞ :=
  p0 (v 0) * ∏ t : Fin k, K (v t.castSucc) (v t.succ)

private lemma chainWeight_snoc {E : Type*} {k : ℕ} (p0 : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (u : Fin (k + 1) → E) (y : E) :
    chainWeight p0 K (Fin.snoc u y) = chainWeight p0 K u * K (u (Fin.last k)) y := by
  let s : Fin (k + 2) → E := Fin.snoc u y
  have h0 : s 0 = u 0 := by dsimp [s]; rw [← Fin.castSucc_zero (n := k + 1), Fin.snoc_castSucc]
  have hs : ∀ t : Fin (k + 1), s t.castSucc = u t := fun t ↦ by dsimp [s]; rw [Fin.snoc_castSucc]
  have hprod : ∏ t : Fin k, K (s t.castSucc.castSucc) (s t.castSucc.succ) =
      ∏ t : Fin k, K (u t.castSucc) (u t.succ) :=
    Finset.prod_congr rfl fun t _ ↦ by rw [hs t.castSucc, ← Fin.castSucc_succ, hs t.succ]
  change p0 (s 0) * ∏ t : Fin (k + 1), K (s t.castSucc) (s t.succ) = _
  rw [h0, Fin.prod_univ_castSucc, hprod, hs (Fin.last k)]; dsimp [s]
  rw [Fin.snoc_last, ← mul_assoc]; rfl

private lemma sum_chainWeight_eq_one {E : Type*} [Fintype E]
    (p0 : E → ℝ≥0∞) (hp0 : ∑ a : E, p0 a = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ a : E, ∑ b : E, K a b = 1) :
    ∀ k : ℕ, ∑ v : Fin (k + 1) → E, chainWeight p0 K v = 1
  | 0 => by
    let heq : (Fin 1 → E) ≃ E := Equiv.funUnique (Fin 1) E
    rw [Fintype.sum_equiv heq _ p0 fun v ↦ by simp [chainWeight, heq]]; exact hp0
  | k + 1 => by
    rw [← Fintype.sum_equiv (snocEquiv k)
      (fun p ↦ chainWeight p0 K (Fin.snoc p.1 p.2)) _ fun _ ↦ rfl, Fintype.sum_prod_type]
    simp_rw [chainWeight_snoc, ← Finset.mul_sum, hK, mul_one]
    exact sum_chainWeight_eq_one p0 hp0 K hK k

private lemma sum_chainWeight_prefix {E : Type*} [Fintype E] [DecidableEq E]
    (p0 : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (hK : ∀ a : E, ∑ b : E, K a b = 1) :
    ∀ (m r : ℕ) (hrm : r ≤ m) (u : Fin (r + 1) → E),
      ∑ v : Fin (m + 1) → E,
        (if (fun j : Fin (r + 1) ↦ v (Fin.castLE (Nat.succ_le_succ hrm) j)) = u then
          chainWeight p0 K v else 0) =
        chainWeight p0 K u
  | m, r, hrm, u => by
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · rw [Finset.sum_eq_single u (fun _ _ h ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (funext fun j ↦ by simpa using congrFun heq j) h) (by simp),
        ite_eq_left (funext fun j ↦ by simp)]
    · cases m with
      | zero => omega
      | succ m =>
        have hrm' : r ≤ m := Nat.lt_succ_iff.mp hlt
        rw [← Fintype.sum_equiv (snocEquiv (E := E) m) (fun p ↦ (if (fun j : Fin (r + 1) ↦
            p.1 (Fin.castLE (Nat.succ_le_succ hrm') j)) = u then chainWeight p0 K p.1 else 0) *
            K (p.1 (Fin.last m)) p.2) _ fun p ↦ ?_, Fintype.sum_prod_type]
        · simp_rw [← Finset.mul_sum, hK, mul_one]; exact sum_chainWeight_prefix p0 K hK m r hrm' u
        · have hsub : (fun j : Fin (r + 1) ↦
              (snocEquiv (E := E) m p) (Fin.castLE (Nat.succ_le_succ hrm) j)) =
              fun j ↦ p.1 (Fin.castLE (Nat.succ_le_succ hrm') j) :=
            funext fun j ↦ by
              dsimp [snocEquiv]
              rw [show Fin.castLE (Nat.succ_le_succ hrm) j =
                (Fin.castLE (Nat.succ_le_succ hrm') j).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          by_cases h1 : (fun j : Fin (r + 1) ↦ p.1 (Fin.castLE (Nat.succ_le_succ hrm') j)) = u
          · rw [ite_eq_left h1, ite_eq_left (hsub.trans h1)]
            exact (chainWeight_snoc p0 K p.1 p.2).symm
          · rw [ite_eq_right h1, zero_mul, ite_eq_right fun h2 ↦ h1 (hsub.symm.trans h2)]

private lemma sum_chainWeight_last_eq {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hKcol : ∀ b : E, ∑ a : E, K a b = 1) [Nonempty E] :
    ∀ (k : ℕ) (b : E),
      ∑ v : Fin (k + 1) → E,
        (if v (Fin.last k) = b then
          chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) K v else 0) =
        (Fintype.card E : ℝ≥0∞)⁻¹
  | 0, b => by
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ b) (fun _ _ hvb ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact heq) hvb) (by simp)]
    simp [chainWeight]
  | k + 1, b => by
    rw [← Fintype.sum_equiv (snocEquiv (E := E) k) (fun p ↦ if p.2 = b then
        chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) K p.1 * K (p.1 (Fin.last k)) b else 0)
        _ fun p ↦ ?_, Fintype.sum_prod_type_right, Finset.sum_eq_single b
      (fun _ _ hyb ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hyb)
      (by simp)]
    · have hfib : (∑ u : Fin (k + 1) → E,
          chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) K u * K (u (Fin.last k)) b) =
          ∑ a : E, (∑ u : Fin (k + 1) → E, if u (Fin.last k) = a then
            chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) K u else 0) * K a b := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun u _ ↦ ?_).symm
        rw [Finset.sum_eq_single (u (Fin.last k)) (fun _ _ h ↦ by simp [h.symm]) (by simp),
          ite_eq_left rfl]
      simp_rw [ite_true]; rw [hfib]; simp_rw [sum_chainWeight_last_eq K hKcol k]
      rw [← Finset.mul_sum, hKcol b, mul_one]
    · have hsn : (snocEquiv (E := E) k p) (Fin.last (k + 1)) = p.2 := by
        dsimp [snocEquiv]; rw [Fin.snoc_last]
      by_cases hb : p.2 = b
      · rw [ite_eq_left hb, ite_eq_left (hsn.trans hb)]
        change chainWeight _ K p.1 * _ = chainWeight _ K (Fin.snoc p.1 p.2)
        rw [chainWeight_snoc, hb]
      · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb (hsn.symm.trans h)]

private noncomputable def doublyStochasticJointPMF {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] (m : ℕ) (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E) :
    PMF (Fin (m + 1) → E) :=
  PMF.ofFintype (chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹)
    (fun a b ↦ ENNReal.ofReal (T a b))) (by
    refine sum_chainWeight_eq_one _ ?_ _ ?_ m
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
    · intro a; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT),
        sum_row_of_mem_doublyStochastic hT a, ENNReal.ofReal_one])

private lemma doublyStochasticJointPMF_map_prefix {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {m : ℕ} (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E)
    {r : ℕ} (hr : r ≤ m) (u : Fin (r + 1) → E) :
    (doublyStochasticJointPMF m T hT).map
        (fun v (j : Fin (r + 1)) ↦ v (Fin.castLE (Nat.succ_le_succ hr) j)) u =
      chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (fun a b ↦ ENNReal.ofReal (T a b)) u := by
  have hK : ∀ a : E, ∑ b : E, ENNReal.ofReal (T a b) = 1 := fun a ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT),
      sum_row_of_mem_doublyStochastic hT a, ENNReal.ofReal_one]
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [eq_comm (a := u), doublyStochasticJointPMF, PMF.ofFintype_apply]
  exact sum_chainWeight_prefix _ _ hK m r hr u

private lemma doublyStochasticJointPMF_map_coord {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {m : ℕ} (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E)
    (i : Fin (m + 1)) :
    (doublyStochasticJointPMF m T hT).map (fun v ↦ v i) = PMF.uniformFintype E := by
  ext b; rw [PMF.uniformFintype_apply]
  have hcomp : (fun v : Fin (m + 1) → E ↦ v i) =
      (fun u : Fin (i.val + 1) → E ↦ u (Fin.last i.val)) ∘
        (fun v (j : Fin (i.val + 1)) ↦ v (Fin.castLE (Nat.succ_le_succ (Fin.is_le i)) j)) :=
    funext fun v ↦ congrArg v (Fin.ext rfl)
  rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp_rw [doublyStochasticJointPMF_map_prefix T hT (Fin.is_le i), eq_comm (a := b)]
  refine sum_chainWeight_last_eq (fun a b ↦ ENNReal.ofReal (T a b)) (fun y ↦ ?_) i.val b
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT),
    sum_col_of_mem_doublyStochastic hT y, ENNReal.ofReal_one]

private lemma doublyStochasticJointPMF_step {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {m : ℕ} (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E)
    (i : Fin (m + 1)) (hi : 1 ≤ i.val) (a b : E) :
    (doublyStochasticJointPMF m T hT).map (fun v ↦ (v ⟨i.val - 1, by omega⟩, v i)) (a, b) =
      (Fintype.card E : ℝ≥0∞)⁻¹ * ENNReal.ofReal (T a b) := by
  let p : ℕ := i.val - 1; have hp1 : p + 1 ≤ m := by dsimp [p]; omega
  have hcomp : (fun v : Fin (m + 1) → E ↦ (v ⟨i.val - 1, by omega⟩, v i)) =
      (fun u : Fin (p + 2) → E ↦ (u (Fin.last p).castSucc, u (Fin.last (p + 1)))) ∘
        (fun v (j : Fin (p + 2)) ↦ v (Fin.castLE (Nat.succ_le_succ hp1) j)) :=
    funext fun v ↦ Prod.ext (congrArg v (Fin.ext rfl))
      (congrArg v (Fin.ext (by simp [Fin.last, p]; omega)))
  rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp_rw [doublyStochasticJointPMF_map_prefix T hT hp1]
  rw [← Fintype.sum_equiv (snocEquiv (E := E) p) (fun q ↦ if q.1 (Fin.last p) = a ∧ q.2 = b then
      chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (fun x y ↦ ENNReal.ofReal (T x y)) q.1 *
        ENNReal.ofReal (T a b) else 0) _ fun q ↦ ?_, Fintype.sum_prod_type_right,
    Finset.sum_eq_single b (fun _ _ hyb ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hyb) (by simp)]
  · have hKcol : ∀ y : E, ∑ x : E, ENNReal.ofReal (T x y) = 1 := fun y ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hT),
        sum_col_of_mem_doublyStochastic hT y, ENNReal.ofReal_one]
    simp_rw [and_true, show ∀ x : Fin (p + 1) → E,
        (if x (Fin.last p) = a then chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹)
          (fun x y ↦ ENNReal.ofReal (T x y)) x * ENNReal.ofReal (T a b) else 0) =
        (if x (Fin.last p) = a then chainWeight (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹)
          (fun x y ↦ ENNReal.ofReal (T x y)) x else 0) * ENNReal.ofReal (T a b) from
      fun _ ↦ by split_ifs <;> simp]
    rw [← Finset.sum_mul, sum_chainWeight_last_eq _ hKcol p a]
  · have h1 : (snocEquiv (E := E) p q) (Fin.last p).castSucc = q.1 (Fin.last p) := by
      dsimp [snocEquiv]; rw [Fin.snoc_castSucc]
    have h2 : (snocEquiv (E := E) p q) (Fin.last (p + 1)) = q.2 := by
      dsimp [snocEquiv]; rw [Fin.snoc_last]
    by_cases hq : q.1 (Fin.last p) = a ∧ q.2 = b
    · rw [ite_eq_left hq, ite_eq_left (Prod.ext (h1.trans hq.1).symm (h2.trans hq.2).symm)]
      change chainWeight _ _ q.1 * _ = chainWeight _ _ (Fin.snoc q.1 q.2)
      rw [chainWeight_snoc, hq.1, hq.2]
    · rw [ite_eq_right hq, ite_eq_right fun heq ↦ hq ⟨h1.symm.trans (congrArg Prod.fst heq).symm,
        h2.symm.trans (congrArg Prod.snd heq).symm⟩]

private lemma doublyStochasticJointPMF_isPMarkovChain {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {m : ℕ} (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E) :
    IsPMarkovChain (doublyStochasticJointPMF m T hT)
      (fun k ↦ RVClass.ofFun fun v : Fin (m + 1) → E ↦ v k) := by
  refine isPMarkovChain_of_edgeProd (Equiv.refl _) (doublyStochasticJointPMF m T hT) _
    (fun _ ↦ rfl) (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (fun _ ↦ 1)
    (fun _ a b ↦ ENNReal.ofReal (T a b)) fun v ↦ ?_
  simp [doublyStochasticJointPMF, chainWeight]

private lemma isPMarkovChain_comp {Ω₁ Ω₂ : Type*} {n : ℕ} (Q : PMF Ω₁) (f : Ω₁ → Ω₂)
    {E : Fin n → Type*} [∀ i, Finite (E i)] (Y : ∀ i : Fin n, Ω₂ → E i)
    (h : IsPMarkovChain (Q.map f) (fun i ↦ RVClass.ofFun (Y i))) :
    IsPMarkovChain Q (fun i ↦ RVClass.ofFun (Y i ∘ f)) := by
  rw [isPMarkovChain_iff_future_past] at h ⊢; intro i hi; have hi' := h i hi
  let V_gt (ω₂ : Ω₂) (k : {k : Fin n // i.val < k.val}) : E k.1 := Y k.1 ω₂
  let V_lt (ω₂ : Ω₂) (k : {k : Fin n // k.val < i.val}) : E k.1 := Y k.1 ω₂
  rw [finsetProd_ofFun_subtype _ _ (fun _ ↦ rfl),
    finsetProd_ofFun_subtype _ _ (fun _ ↦ rfl), pIndep_ofFun_iff] at hi'
  change PIndep Q (finsetProd (fun i ↦ RVClass.ofFun fun ω ↦ Y i (f ω)) _)
    (finsetProd (fun i ↦ RVClass.ofFun fun ω ↦ Y i (f ω)) _) (RVClass.ofFun (Y i ∘ f))
  rw [finsetProd_ofFun_subtype _ _ (fun _ ↦ rfl),
    finsetProd_ofFun_subtype _ _ (fun _ ↦ rfl), pIndep_ofFun_iff]; intro a b c
  change Q.map ((fun ω₂ ↦ ((V_gt ω₂, V_lt ω₂), Y i ω₂)) ∘ f) ((a, b), c) * Q.map (Y i ∘ f) c =
    Q.map ((fun ω₂ ↦ (V_gt ω₂, Y i ω₂)) ∘ f) (a, c) *
      Q.map ((fun ω₂ ↦ (V_lt ω₂, Y i ω₂)) ∘ f) (b, c)
  simp_rw [← PMF.map_comp]; exact hi' a b c

private lemma klFun_uniform_eq {Ω E : Type*} [Countable Ω] [Fintype E] [Nonempty E]
    (X : Ω → E) {P Q : PMF Ω} (hAC : IsACPMF P Q) (hQ : Q.map X = PMF.uniformFintype E) :
    klFun (RVClass.ofFun X) ⟨(P, ![Q]), fun i ↦ by fin_cases i; exact hAC⟩ =
      Real.log (Fintype.card E) - rvShannonEntropy X P := by
  let t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 } := ⟨(P, ![Q]), fun i ↦ by fin_cases i; exact hAC⟩
  change klFun (RVClass.ofFun X) t = Real.log (Fintype.card E) - rvShannonEntropy X P
  rw [klFun_eq_discreteKLDiv, InformationTheory.discreteKLDiv_eq_sum, rvShannonEntropy_def,
    InformationTheory.pmfShannonEntropyReal_def]; dsimp only [t, Matrix.cons_val_zero]
  have hterm : ∀ a : E,
      (P.map X a).toReal * Real.log ((P.map X a).toReal / (Q.map X a).toReal) =
        (P.map X a).toReal * Real.log (Fintype.card E) -
          Real.negMulLog (P.map X a).toReal := fun a ↦ by
    rw [show (Q.map X a).toReal = (Fintype.card E : ℝ)⁻¹ by
      rw [hQ, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast], Real.negMulLog]
    by_cases hp : (P.map X a).toReal = 0
    · simp only [hp, neg_zero, zero_mul, sub_zero]
    · rw [div_inv_eq_mul, Real.log_mul hp (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hs : ∑ a : E, P.map X a = 1 := (tsum_fintype _).symm.trans (P.map X).tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ (P.map X).apply_ne_top a), hs, ENNReal.toReal_one, one_mul]

/-- **Second Law of Thermodynamics** (`cor:second_law_thermo`):
for a Markov chain `X : Fin n → Ω → E` with surjective joint evaluation and time-independent
doubly stochastic transition matrix `T`, Shannon entropy is nondecreasing over time. -/
theorem entropy_mono_of_doublyStochastic {Ω E : Type*} [Countable Ω] [Fintype E] [DecidableEq E]
    {n : ℕ} (X : Fin n → Ω → E)
    (hsurj : Function.Surjective (fun ω (i : Fin n) ↦ X i ω))
    (P : PMF Ω) (hP_mc : IsPMarkovChain P (fun i ↦ RVClass.ofFun (X i)))
    (T : Matrix E E ℝ) (hT : T ∈ doublyStochastic ℝ E)
    (hPT : ∀ (i : Fin n) (hi : 1 ≤ i.val) (a b : E)
      (ha : P.map (X ⟨i.val - 1, by omega⟩) a ≠ 0),
      (P.fiberCond (X ⟨i.val - 1, by omega⟩) a ha).map (X i) b = ENNReal.ofReal (T a b)) :
    ∀ i j : Fin n, i ≤ j → rvShannonEntropy (X i) P ≤ rvShannonEntropy (X j) P := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    classical
    obtain ⟨ω₀, _⟩ := P.support_nonempty; have _ : Nonempty E := ⟨X 0 ω₀⟩
    let X_joint : Ω → (Fin (m + 1) → E) := fun ω k ↦ X k ω
    let Qj := doublyStochasticJointPMF m T hT
    let pick (v : Fin (m + 1) → E) : Ω := (hsurj v).choose
    have hpick : ∀ v, X_joint (pick v) = v := fun v ↦ (hsurj v).choose_spec
    let Q_weight (ω : Ω) : ℝ≥0∞ := let v := X_joint ω
      if P.map X_joint v ≠ 0 then Qj v * (P ω / P.map X_joint v)
      else if ω = pick v then Qj v else 0
    have hfib_sum : ∀ v : Fin (m + 1) → E,
        ∑' ω : Ω, (if X_joint ω = v then Q_weight ω else 0) = Qj v := fun v ↦ by
      by_cases hv : P.map X_joint v ≠ 0
      · have hcongr : (∑' ω : Ω, if X_joint ω = v then Q_weight ω else 0) =
            ∑' ω : Ω, (if v = X_joint ω then P ω else 0) * (Qj v / P.map X_joint v) :=
          tsum_congr fun ω ↦ by
            by_cases hω : X_joint ω = v
            · dsimp only [Q_weight]
              rw [ite_eq_left hω, ite_eq_left hω.symm, hω, ite_eq_left hv, div_eq_mul_inv,
                div_eq_mul_inv]; ac_rfl
            · rw [ite_eq_right hω, ite_eq_right fun h ↦ hω h.symm, zero_mul]
        have hmap : (∑' ω : Ω, if v = X_joint ω then P ω else 0) = P.map X_joint v := by
          rw [PMF.map_apply]; exact tsum_congr fun _ ↦ by split_ifs <;> rfl
        rw [hcongr, ENNReal.tsum_mul_right, hmap, mul_comm,
          ENNReal.div_mul_cancel hv ((P.map X_joint).apply_ne_top v)]
      · refine (tsum_congr fun ω ↦ ?_).trans (tsum_ite_eq (pick v) (fun _ ↦ Qj v))
        by_cases hω : ω = pick v
        · subst hω; dsimp only [Q_weight]
          rw [ite_eq_left (hpick v), hpick v, ite_eq_right hv, ite_eq_left rfl]
        · by_cases hXv : X_joint ω = v
          · dsimp only [Q_weight]; rw [ite_eq_left hXv, hXv, ite_eq_right hv, ite_eq_right hω]
          · rw [ite_eq_right hXv, ite_eq_right hω]
    have hsum_one : ∑' ω : Ω, Q_weight ω = 1 := by
      rw [show (fun ω : Ω ↦ Q_weight ω) =
          fun ω ↦ ∑ v : Fin (m + 1) → E, if X_joint ω = v then Q_weight ω else 0 from
          funext fun ω ↦ (Finset.sum_eq_single (X_joint ω) (fun _ _ h ↦ ite_eq_right_iff.mpr
            fun h' ↦ absurd h'.symm h) (by simp)).trans (ite_eq_left rfl) |>.symm,
        Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      simp_rw [hfib_sum]; exact (tsum_fintype _).symm.trans Qj.tsum_coe
    let Q : PMF Ω := ⟨Q_weight, CompleteLattice.summable.hasSum_iff.2 hsum_one⟩
    have hQ_map_joint : Q.map X_joint = Qj := by
      ext v; rw [PMF.map_apply]
      refine (tsum_congr fun ω ↦ by split_ifs <;> first | rfl | (exfalso; simp_all)).trans
        (hfib_sum v)
    have hAC : IsACPMF P Q := by
      intro ω hQ0; by_contra hP0; let v := X_joint ω
      have hv_ne : P.map X_joint v ≠ 0 := pmf_map_ne_zero P X_joint hP0
      have hQj_ne : Qj v ≠ 0 := by
        simp only [Qj, doublyStochasticJointPMF, PMF.ofFintype_apply, chainWeight, ne_eq,
          mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or,
          Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]; intro t ht0
        have h_prev_ne := pmf_map_ne_zero P (X t.castSucc) hP0
        have hprev : (⟨t.succ.val - 1, by omega⟩ : Fin (m + 1)) = t.castSucc := Fin.ext (by simp)
        have hstep_eq' := hPT t.succ (Nat.succ_le_succ (Nat.zero_le _)) (v t.castSucc) (v t.succ)
          (by rwa [hprev])
        rw [fiberCond_map_apply, hprev, ← fiberCond_map_apply P (X t.castSucc) (X t.succ) _
          h_prev_ne] at hstep_eq'
        exact ((fiberCond_map_ne_zero_iff P _ _ _ h_prev_ne _).mpr
          (pmf_map_ne_zero P (fun ω' ↦ (X t.castSucc ω', X t.succ ω')) hP0))
          (hstep_eq'.trans ht0)
      have hQ_ne : Q ω ≠ 0 := by
        change Q_weight ω ≠ 0; dsimp only [Q_weight]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_ne h]
        exact mul_ne_zero hQj_ne (ENNReal.div_ne_zero.mpr ⟨hP0, (P.map X_joint).apply_ne_top v⟩)
      exact hQ_ne hQ0
    have hQ_mc : IsPMarkovChain Q (fun k ↦ RVClass.ofFun (X k)) := by
      have h1 := doublyStochasticJointPMF_isPMarkovChain (m := m) T hT
      change IsPMarkovChain Qj _ at h1; rw [← hQ_map_joint] at h1
      exact isPMarkovChain_comp Q X_joint (fun k v ↦ v k) h1
    have hQ_coord : ∀ k : Fin (m + 1), Q.map (X k) = PMF.uniformFintype E := fun k ↦ by
      rw [show X k = (fun v : Fin (m + 1) → E ↦ v k) ∘ X_joint from rfl, ← PMF.map_comp,
        hQ_map_joint]; exact doublyStochasticJointPMF_map_coord T hT k
    have h_eq_trans : IsEqualTransitions (fun k ↦ RVClass.ofFun (X k)) P Q := by
      rw [isEqualTransitions_ofFun_iff]
      refine ⟨hAC, hP_mc, hQ_mc, fun k hk a haP _ ↦ PMF.ext fun b ↦ ?_⟩
      rw [hPT k hk a b haP, fiberCond_map_apply]; let prev : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      rw [show Q.map (fun ω ↦ (X prev ω, X k ω)) (a, b) = Qj.map (fun v ↦ (v prev, v k)) (a, b)
          from by rw [← hQ_map_joint, PMF.map_comp]; rfl,
        show Q.map (X prev) a = Qj.map (fun v ↦ v prev) a from by
          rw [← hQ_map_joint, PMF.map_comp]; rfl,
        doublyStochasticJointPMF_step T hT k hk a b, doublyStochasticJointPMF_map_coord T hT prev,
        PMF.uniformFintype_apply, mul_comm, ENNReal.mul_div_cancel_right
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
    intro i j hij
    let tAC : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 } :=
      ⟨(P, ![Q]), fun k ↦ by fin_cases k; exact hAC⟩
    have hkl := klFun_antitone_of_physicsProp (fun k ↦ RVClass.ofFun (X k)) h_eq_trans hij
      (t := tAC)
    rw [klFun_uniform_eq (X i) hAC (hQ_coord i), klFun_uniform_eq (X j) hAC (hQ_coord j)] at hkl
    linarith

end DoublyStochasticChain

end SecondLaw

section DiffusionModels

/-- Canonical finite product space `E_X × (∀ t : Fin (T + 1), E_Z t)` for diffusion models
(`sec:diffusion_models`), with `T + 1 ≥ 1` latent variables `Z₀, ..., Z_T` corresponding to
`Z₁, ..., Z_T` in the paper. -/
abbrev DiffusionSpace (T : ℕ) (E_X : Type*) (E_Z : Fin (T + 1) → Type*) : Type _ :=
  E_X × (∀ t : Fin (T + 1), E_Z t)

/-- Data projection `X : DiffusionSpace T E_X E_Z → E_X`. -/
def diffX {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*} (ω : DiffusionSpace T E_X E_Z) : E_X :=
  ω.1

lemma diffX_def {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    (ω : DiffusionSpace T E_X E_Z) : diffX ω = ω.1 := rfl

/-- Latent variable projection `Z_t : DiffusionSpace T E_X E_Z → E_Z t`. -/
def diffZ {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    (t : Fin (T + 1)) (ω : DiffusionSpace T E_X E_Z) : E_Z t := ω.2 t

lemma diffZ_def {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    (t : Fin (T + 1)) (ω : DiffusionSpace T E_X E_Z) : diffZ t ω = ω.2 t := rfl

/-- Sequence of `(T + 2)` random-variable equivalence classes `[X, Z₀, ..., Z_T]` on
`DiffusionSpace T E_X E_Z`. -/
def diffChain {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*} [Finite E_X] [∀ t, Finite (E_Z t)] :
    Fin (T + 2) → RVClass (DiffusionSpace T E_X E_Z) :=
  Fin.cases (RVClass.ofFun diffX) (fun t ↦ RVClass.ofFun (diffZ t))

lemma diffChain_def {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Finite (E_Z t)] :
    diffChain (T := T) (E_X := E_X) (E_Z := E_Z) =
      Fin.cases (RVClass.ofFun diffX) (fun t ↦ RVClass.ofFun (diffZ t)) := rfl

@[simp] lemma diffChain_zero {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Finite (E_Z t)] :
    diffChain (T := T) (E_X := E_X) (E_Z := E_Z) 0 = RVClass.ofFun diffX := rfl

@[simp] lemma diffChain_succ {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Finite (E_Z t)] (t : Fin (T + 1)) :
    diffChain (T := T) (E_X := E_X) (E_Z := E_Z) t.succ = RVClass.ofFun (diffZ t) := rfl

private lemma sum_forwardLatent_eq_one :
    ∀ (T : ℕ) (E_Z : Fin (T + 1) → Type*) [∀ t, Fintype (E_Z t)]
      (q0 : PMF (E_Z 0)) (step : ∀ t : Fin T, E_Z t.castSucc → PMF (E_Z t.succ)),
      ∑ z : (∀ t : Fin (T + 1), E_Z t),
        q0 (z 0) * ∏ t : Fin T, step t (z t.castSucc) (z t.succ) = 1
  | 0, E_Z, _, q0, _ => by
    let heq : (∀ t : Fin 1, E_Z t) ≃ E_Z 0 :=
      ⟨fun z ↦ z 0, fun y t ↦ Fin.fin_one_eq_zero t ▸ y,
        fun _ ↦ funext fun t ↦ by have ht := Fin.fin_one_eq_zero t; subst ht; rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv heq _ (fun y ↦ q0 y) fun z ↦ by
      simp only [Fin.prod_univ_zero, mul_one]; rfl]
    exact (tsum_fintype _).symm.trans q0.tsum_coe
  | k + 1, E_Z, _, q0, step => by
    let e : (∀ t : Fin (k + 2), E_Z t) ≃
        (∀ t : Fin (k + 1), E_Z t.castSucc) × E_Z (Fin.last k).succ :=
      ⟨fun z ↦ (fun t ↦ z t.castSucc, z (Fin.last k).succ), fun p ↦ Fin.lastCases p.2 p.1,
        fun _ ↦ funext fun t ↦ by cases t using Fin.lastCases <;> simp,
        fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)⟩
    rw [Fintype.sum_equiv e _
      (fun p ↦ (q0 (p.1 0) * ∏ t : Fin k, step t.castSucc (p.1 t.castSucc) (p.1 t.succ)) *
        step (Fin.last k) (p.1 (Fin.last k)) p.2)
      (fun z ↦ by rw [Fin.prod_univ_castSucc]; dsimp [e]; rw [mul_assoc]), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun u : ∀ t : Fin (k + 1), E_Z t.castSucc ↦
      (tsum_fintype _).symm.trans (step (Fin.last k) (u (Fin.last k))).tsum_coe, mul_one]
    exact sum_forwardLatent_eq_one k (fun t ↦ E_Z t.castSucc) q0 (fun t ↦ step t.castSucc)

/-- Joint forward noising distribution
`Q(X, Z) = Q₀(X) Q₁(Z₀ | X) ∏ₜ Q_step(Z_{t+1} | Z_t)` on `DiffusionSpace T E_X E_Z`. -/
noncomputable def diffusionForwardPMF {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (Q₀ : PMF E_X) (Q₁ : E_X → PMF (E_Z 0))
    (Q_step : ∀ t : Fin T, E_Z t.castSucc → PMF (E_Z t.succ)) :
    PMF (DiffusionSpace T E_X E_Z) :=
  PMF.ofFintype
    (fun ω ↦ Q₀ ω.1 * Q₁ ω.1 (ω.2 0) * ∏ t : Fin T, Q_step t (ω.2 t.castSucc) (ω.2 t.succ)) (by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_forwardLatent_eq_one T E_Z _ Q_step, mul_one]
    exact (tsum_fintype _).symm.trans Q₀.tsum_coe)

@[simp] lemma diffusionForwardPMF_apply {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (Q₀ : PMF E_X) (Q₁ : E_X → PMF (E_Z 0))
    (Q_step : ∀ t : Fin T, E_Z t.castSucc → PMF (E_Z t.succ)) (ω : DiffusionSpace T E_X E_Z) :
    diffusionForwardPMF Q₀ Q₁ Q_step ω =
      Q₀ ω.1 * Q₁ ω.1 (ω.2 0) * ∏ t : Fin T, Q_step t (ω.2 t.castSucc) (ω.2 t.succ) := rfl

private lemma sum_reverseLatent_eq_one :
    ∀ (T : ℕ) (E_Z : Fin (T + 1) → Type*) [∀ t, Fintype (E_Z t)]
      (prior : PMF (E_Z (Fin.last T)))
      (step : ∀ t : Fin T, E_Z t.succ → PMF (E_Z t.castSucc)),
      ∑ z : (∀ t : Fin (T + 1), E_Z t),
        prior (z (Fin.last T)) * ∏ t : Fin T, step t (z t.succ) (z t.castSucc) = 1
  | 0, E_Z, _, prior, _ => by
    let heq : (∀ t : Fin 1, E_Z t) ≃ E_Z (Fin.last 0) :=
      ⟨fun z ↦ z (Fin.last 0), fun y t ↦ Fin.fin_one_eq_zero t ▸ y,
        fun _ ↦ funext fun t ↦ by have ht := Fin.fin_one_eq_zero t; subst ht; rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv heq _ (fun y ↦ prior y) fun z ↦ by
      simp only [Fin.prod_univ_zero, mul_one]; rfl]
    exact (tsum_fintype fun y : E_Z (Fin.last 0) ↦ prior y).symm.trans prior.tsum_coe
  | k + 1, E_Z, _, prior, step => by
    let e : (∀ t : Fin (k + 2), E_Z t) ≃
        E_Z (Fin.castSucc 0) × (∀ t : Fin (k + 1), E_Z t.succ) :=
      ⟨fun z ↦ (z (Fin.castSucc 0), Fin.tail z), fun p ↦ Fin.cons p.1 p.2,
        Fin.cons_self_tail, fun p ↦ Prod.ext (Fin.cons_zero p.1 p.2) (Fin.tail_cons p.1 p.2)⟩
    rw [Fintype.sum_equiv e _
      (fun p ↦ (prior (p.2 (Fin.last k)) *
        ∏ t : Fin k, step t.succ (p.2 t.succ) (p.2 t.castSucc)) * step 0 (p.2 0) p.1)
      (fun z ↦ by rw [Fin.prod_univ_succ]; dsimp [e]; ac_rfl), Fintype.sum_prod_type_right]
    dsimp only; refine (Finset.sum_congr rfl fun z' _ ↦ ?_).trans
      (sum_reverseLatent_eq_one k (fun t ↦ E_Z t.succ) prior (fun t ↦ step t.succ))
    rw [← Finset.mul_sum, (tsum_fintype fun y : E_Z (Fin.castSucc 0) ↦ step 0 (z' 0) y).symm.trans
      (step 0 (z' 0)).tsum_coe, mul_one]

/-- Joint reverse generative distribution
`P(X, Z) = P_prior(Z_T) (∏ₜ P_step(Z_t | Z_{t+1})) P_dec(X | Z₀)` on `DiffusionSpace T E_X E_Z`. -/
noncomputable def diffusionReversePMF {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (P_prior : PMF (E_Z (Fin.last T)))
    (P_step : ∀ t : Fin T, E_Z t.succ → PMF (E_Z t.castSucc)) (P_dec : E_Z 0 → PMF E_X) :
    PMF (DiffusionSpace T E_X E_Z) :=
  PMF.ofFintype
    (fun ω ↦ P_prior (ω.2 (Fin.last T)) *
      (∏ t : Fin T, P_step t (ω.2 t.succ) (ω.2 t.castSucc)) * P_dec (ω.2 0) ω.1) (by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum, fun z : ∀ t : Fin (T + 1), E_Z t ↦
      (tsum_fintype _).symm.trans (P_dec (z 0)).tsum_coe, mul_one]
    exact sum_reverseLatent_eq_one T E_Z P_prior P_step)

@[simp] lemma diffusionReversePMF_apply {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (P_prior : PMF (E_Z (Fin.last T)))
    (P_step : ∀ t : Fin T, E_Z t.succ → PMF (E_Z t.castSucc)) (P_dec : E_Z 0 → PMF E_X)
    (ω : DiffusionSpace T E_X E_Z) :
    diffusionReversePMF P_prior P_step P_dec ω =
      P_prior (ω.2 (Fin.last T)) *
        (∏ t : Fin T, P_step t (ω.2 t.succ) (ω.2 t.castSucc)) * P_dec (ω.2 0) ω.1 := rfl

section DiffEquivSec
universe u₁ u₂

private def diffTarget (T : ℕ) (E_X : Type u₁) (E_Z : Fin (T + 1) → Type u₂) :
    Fin (T + 2) → Type (max u₁ u₂) :=
  Fin.cases (ULift.{u₂} E_X) (fun t ↦ ULift.{u₁} (E_Z t))

private lemma finite_diffTarget {T : ℕ} {E_X : Type u₁} {E_Z : Fin (T + 1) → Type u₂}
    [Finite E_X] [∀ t, Finite (E_Z t)] (k : Fin (T + 2)) : Finite (diffTarget T E_X E_Z k) := by
  cases k using Fin.cases with
  | zero => exact Finite.of_equiv E_X Equiv.ulift.symm
  | succ t => exact Finite.of_equiv (E_Z t) Equiv.ulift.symm

private def diffEquiv (T : ℕ) (E_X : Type u₁) (E_Z : Fin (T + 1) → Type u₂) :
    DiffusionSpace T E_X E_Z ≃ ∀ k : Fin (T + 2), diffTarget T E_X E_Z k where
  toFun ω := Fin.cases (ULift.up ω.1) (fun t ↦ ULift.up (ω.2 t))
  invFun v := ((v 0).down, fun t ↦ (v t.succ).down)
  left_inv _ := rfl
  right_inv v := funext fun k ↦ by cases k using Fin.cases <;> rfl

private lemma diffChain_eq_diffEquiv {T : ℕ} {E_X : Type u₁} {E_Z : Fin (T + 1) → Type u₂}
    [Finite E_X] [∀ t, Finite (E_Z t)] [∀ k, Finite (diffTarget T E_X E_Z k)]
    (k : Fin (T + 2)) :
    diffChain (T := T) (E_X := E_X) (E_Z := E_Z) k =
      RVClass.ofFun (fun ω ↦ diffEquiv T E_X E_Z ω k) := by
  cases k using Fin.cases with
  | zero => rw [diffChain_zero]; ext ω₁ ω₂; exact ⟨congrArg ULift.up, congrArg ULift.down⟩
  | succ t => rw [diffChain_succ]; ext ω₁ ω₂; exact ⟨congrArg ULift.up, congrArg ULift.down⟩

/-- Forward diffusion process `diffusionForwardPMF Q₀ Q₁ Q_step` forms a Markov chain along
`diffChain` (`sec:diffusion_models`). -/
theorem diffusionForwardPMF_isPMarkovChain {T : ℕ} {E_X : Type u₁} {E_Z : Fin (T + 1) → Type u₂}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (Q₀ : PMF E_X) (Q₁ : E_X → PMF (E_Z 0))
    (Q_step : ∀ t : Fin T, E_Z t.castSucc → PMF (E_Z t.succ)) :
    IsPMarkovChain (diffusionForwardPMF Q₀ Q₁ Q_step) diffChain := by
  have _ : ∀ k, Finite (diffTarget T E_X E_Z k) := finite_diffTarget
  refine isPMarkovChain_of_edgeProd (diffEquiv T E_X E_Z) (diffusionForwardPMF Q₀ Q₁ Q_step)
    diffChain diffChain_eq_diffEquiv (fun x ↦ Q₀ x.down) (fun _ ↦ 1)
    (Fin.cases (fun x z0 ↦ Q₁ x.down z0.down) (fun s za zb ↦ Q_step s za.down zb.down))
    fun ω ↦ ?_
  rw [diffusionForwardPMF_apply, Fin.prod_univ_succ]
  change Q₀ ω.1 * Q₁ ω.1 (ω.2 0) * ∏ t : Fin T, Q_step t (ω.2 t.castSucc) (ω.2 t.succ) =
    Q₀ ω.1 * 1 * (Q₁ ω.1 (ω.2 0) * ∏ t : Fin T, Q_step t (ω.2 t.castSucc) (ω.2 t.succ))
  rw [mul_one, mul_assoc]

/-- Reverse diffusion process `diffusionReversePMF P_prior P_step P_dec` forms a Markov chain
along `diffChain` (`sec:diffusion_models`). -/
theorem diffusionReversePMF_isPMarkovChain {T : ℕ} {E_X : Type u₁} {E_Z : Fin (T + 1) → Type u₂}
    [Fintype E_X] [∀ t, Fintype (E_Z t)] (P_prior : PMF (E_Z (Fin.last T)))
    (P_step : ∀ t : Fin T, E_Z t.succ → PMF (E_Z t.castSucc)) (P_dec : E_Z 0 → PMF E_X) :
    IsPMarkovChain (diffusionReversePMF P_prior P_step P_dec) diffChain := by
  have _ : ∀ k, Finite (diffTarget T E_X E_Z k) := finite_diffTarget
  refine isPMarkovChain_of_edgeProd (diffEquiv T E_X E_Z)
    (diffusionReversePMF P_prior P_step P_dec) diffChain diffChain_eq_diffEquiv
    (fun _ ↦ 1) (fun zT ↦ P_prior zT.down)
    (Fin.cases (fun x z0 ↦ P_dec z0.down x.down) (fun s za zb ↦ P_step s zb.down za.down))
    fun ω ↦ ?_
  rw [diffusionReversePMF_apply, Fin.prod_univ_succ]
  change P_prior (ω.2 (Fin.last T)) * (∏ t : Fin T, P_step t (ω.2 t.succ) (ω.2 t.castSucc)) *
      P_dec (ω.2 0) ω.1 =
    1 * P_prior (ω.2 (Fin.last T)) *
      (P_dec (ω.2 0) ω.1 * ∏ t : Fin T, P_step t (ω.2 t.succ) (ω.2 t.castSucc))
  rw [one_mul]; ac_rfl

end DiffEquivSec

/-- Evidence lower bound (ELBO) `L(x) = ∑_z Q(z | x) log (P(x, z) / Q(z | x))`
(`pro:evidence_lower_bound`). -/
noncomputable def diffusionElbo {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [∀ t, Fintype (E_Z t)]
    (Q P : PMF (DiffusionSpace T E_X E_Z)) (x : E_X) (hx : Q.map diffX x ≠ 0) : ℝ :=
  ∑ z : (∀ t : Fin (T + 1), E_Z t),
    ((Q.fiberCond diffX x hx).map Prod.snd z).toReal *
      Real.log ((P (x, z)).toReal / ((Q.fiberCond diffX x hx).map Prod.snd z).toReal)

lemma diffusionElbo_def {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [∀ t, Fintype (E_Z t)]
    (Q P : PMF (DiffusionSpace T E_X E_Z)) (x : E_X) (hx : Q.map diffX x ≠ 0) :
    diffusionElbo Q P x hx =
      ∑ z : (∀ t : Fin (T + 1), E_Z t),
        ((Q.fiberCond diffX x hx).map Prod.snd z).toReal *
          Real.log ((P (x, z)).toReal / ((Q.fiberCond diffX x hx).map Prod.snd z).toReal) := rfl

private lemma pmf_map_eq_of_preimage {Ω α β : Type*} (P : PMF Ω) {f : Ω → α} {g : Ω → β}
    {a : α} {b : β} (hiff : ∀ ω, f ω = a ↔ g ω = b) : P.map f a = P.map g b := by
  rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun ω ↦ by
    by_cases hf : f ω = a
    · simp [hf, (hiff ω).mp hf]
    · simp [Ne.symm hf, Ne.symm (fun h ↦ hf ((hiff ω).mpr h))]

private lemma pmf_fiberCond_eq_of_preimage {Ω α β : Type*} (P : PMF Ω) {f : Ω → α} {g : Ω → β}
    {a : α} {b : β} (hiff : ∀ ω, f ω = a ↔ g ω = b) (ha : P.map f a ≠ 0) (hb : P.map g b ≠ 0) :
    P.fiberCond f a ha = P.fiberCond g b hb := by
  ext ω; rw [PMF.fiberCond_apply, PMF.fiberCond_apply,
    show f ⁻¹' {a} = g ⁻¹' {b} from Set.ext hiff, pmf_map_eq_of_preimage P hiff]

private lemma fiberCond_diffX_map_snd_apply {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    (R : PMF (DiffusionSpace T E_X E_Z)) (x : E_X) (hx : R.map diffX x ≠ 0)
    (z : ∀ t : Fin (T + 1), E_Z t) :
    (R.fiberCond diffX x hx).map Prod.snd z = R (x, z) / R.map diffX x := by
  classical
  rw [fiberCond_map_apply, PMF.map_apply]; congr 1
  refine (tsum_congr fun ω ↦ by
    split_ifs <;> first | rfl | (exfalso; simp_all [diffX, Prod.ext_iff])).trans
    (tsum_ite_eq (x, z) fun ω : DiffusionSpace T E_X E_Z ↦ R ω)

private lemma fiberCond_snd_map_diffX_apply {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    (R : PMF (DiffusionSpace T E_X E_Z)) (z : ∀ t : Fin (T + 1), E_Z t)
    (hz : R.map Prod.snd z ≠ 0) (x : E_X) :
    (R.fiberCond Prod.snd z hz).map diffX x = R (x, z) / R.map Prod.snd z := by
  classical
  rw [fiberCond_map_apply, PMF.map_apply]; congr 1
  refine (tsum_congr fun ω ↦ by
    split_ifs <;> first | rfl | (exfalso; simp_all [diffX, Prod.ext_iff])).trans
    (tsum_ite_eq (x, z) fun ω : DiffusionSpace T E_X E_Z ↦ R ω)

private lemma p_map_diffX_ne_zero_of_ac {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    {Q P : PMF (DiffusionSpace T E_X E_Z)} {x : E_X} (hx : Q.map diffX x ≠ 0)
    (h_ac : IsACPMF (Q.fiberCond diffX x hx) P) : P.map diffX x ≠ 0 := by
  obtain ⟨ω₀, hω₀⟩ := (Q.fiberCond diffX x hx).support_nonempty; have hω₀' := hω₀
  rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω₀'
  exact hω₀'.1 ▸ pmf_map_ne_zero P diffX fun h0 ↦ (PMF.mem_support_iff _ _).mp hω₀ (h_ac ω₀ h0)

private lemma fiberCond_diffX_snd_ne_zero {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    {Q P : PMF (DiffusionSpace T E_X E_Z)} {x : E_X} {hx : Q.map diffX x ≠ 0}
    (h_ac : IsACPMF (Q.fiberCond diffX x hx) P) {z : ∀ t : Fin (T + 1), E_Z t}
    (hzQ : (Q.fiberCond diffX x hx).map Prod.snd z ≠ 0) : P (x, z) ≠ 0 := by
  have hQ_xz : Q (x, z) ≠ 0 := fun h0 ↦ hzQ (by
    have := fiberCond_diffX_map_snd_apply Q x hx z; rwa [h0, ENNReal.zero_div] at this)
  refine fun h0 ↦ absurd (h_ac (x, z) h0) ?_
  rw [PMF.fiberCond_apply, Set.indicator_of_mem (rfl : (x, z) ∈ diffX ⁻¹' {x})]
  exact mul_ne_zero hQ_xz (ENNReal.inv_ne_zero.mpr ((Q.map diffX).apply_ne_top x))

private lemma sum_map_snd_toReal_eq_one {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [∀ t, Fintype (E_Z t)] (R : PMF (DiffusionSpace T E_X E_Z)) :
    ∑ z : (∀ t : Fin (T + 1), E_Z t), (R.map Prod.snd z).toReal = 1 := by
  have h1 : ∑ z : (∀ t : Fin (T + 1), E_Z t), R.map Prod.snd z = 1 :=
    (tsum_fintype _).symm.trans (R.map Prod.snd).tsum_coe
  rw [← ENNReal.toReal_sum (fun z _ ↦ (R.map Prod.snd).apply_ne_top z), h1, ENNReal.toReal_one]

/-- **ELBO upper bound** (`pro:evidence_lower_bound`, part 1):
`diffusionElbo Q P x hx ≤ log P(x)`. -/
theorem diffusion_elbo_le_log {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [∀ t, Fintype (E_Z t)]
    (Q P : PMF (DiffusionSpace T E_X E_Z)) (x : E_X) (hx : Q.map diffX x ≠ 0)
    (h_ac : IsACPMF (Q.fiberCond diffX x hx) P) :
    diffusionElbo Q P x hx ≤ Real.log (P.map diffX x).toReal := by
  let Qx := Q.fiberCond diffX x hx
  have hxP : P.map diffX x ≠ 0 := p_map_diffX_ne_zero_of_ac hx h_ac
  let Px := P.fiberCond diffX x hxP
  have hPx_pos : 0 < (P.map diffX x).toReal := ENNReal.toReal_pos hxP ((P.map diffX).apply_ne_top x)
  have hsplit : ∀ z : ∀ t : Fin (T + 1), E_Z t,
      (Qx.map Prod.snd z).toReal * Real.log ((P (x, z)).toReal / (Qx.map Prod.snd z).toReal) =
        (Qx.map Prod.snd z).toReal * Real.log (P.map diffX x).toReal -
          (Qx.map Prod.snd z).toReal *
            Real.log ((Qx.map Prod.snd z).toReal / (Px.map Prod.snd z).toReal) := fun z ↦ by
    by_cases hzQ : Qx.map Prod.snd z = 0
    · simp [hzQ]
    · have hzP : Px.map Prod.snd z ≠ 0 := by
        rw [fiberCond_diffX_map_snd_apply P x hxP z]
        exact ENNReal.div_ne_zero.mpr
          ⟨fiberCond_diffX_snd_ne_zero h_ac hzQ, (P.map diffX).apply_ne_top x⟩
      have hP_mul : P (x, z) = P.map diffX x * Px.map Prod.snd z := by
        rw [fiberCond_diffX_map_snd_apply P x hxP z, mul_comm,
          ENNReal.div_mul_cancel hxP ((P.map diffX).apply_ne_top x)]
      rw [hP_mul, ENNReal.toReal_mul, mul_div_assoc, Real.log_mul hPx_pos.ne'
          (div_pos (ENNReal.toReal_pos hzP ((Px.map Prod.snd).apply_ne_top z))
            (ENNReal.toReal_pos hzQ ((Qx.map Prod.snd).apply_ne_top z))).ne',
        show Real.log ((Px.map Prod.snd z).toReal / (Qx.map Prod.snd z).toReal) =
          -Real.log ((Qx.map Prod.snd z).toReal / (Px.map Prod.snd z).toReal) from by
          rw [← Real.log_inv, inv_div]]; ring
  rw [diffusionElbo_def]
  change (∑ z : ∀ t : Fin (T + 1), E_Z t,
      (Qx.map Prod.snd z).toReal * Real.log ((P (x, z)).toReal / (Qx.map Prod.snd z).toReal)) ≤ _
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_map_snd_toReal_eq_one Qx,
    one_mul, ← InformationTheory.discreteKLDiv_eq_sum]
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv
      (fun z ↦ (Qx.map Prod.snd z).toReal) (fun z ↦ (Px.map Prod.snd z).toReal) := by
    refine InformationTheory.discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) (sum_map_snd_toReal_eq_one Qx)
      (sum_map_snd_toReal_eq_one Px) fun z hz ↦ ?_
    have hz0 : Px.map Prod.snd z = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right ((Px.map Prod.snd).apply_ne_top z)
    rw [fiberCond_diffX_map_snd_apply P x hxP z, ENNReal.div_eq_inv_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, or_iff_right ((P.map diffX).apply_ne_top x)] at hz0
    have hQx0 : Qx (x, z) = 0 := h_ac (x, z) hz0; dsimp only [Qx] at hQx0
    rw [PMF.fiberCond_apply, Set.indicator_of_mem (rfl : (x, z) ∈ diffX ⁻¹' {x}), mul_eq_zero,
      ENNReal.inv_eq_zero, or_iff_left ((Q.map diffX).apply_ne_top x)] at hQx0
    rw [fiberCond_diffX_map_snd_apply Q x hx z, hQx0, ENNReal.zero_div, ENNReal.toReal_zero]
  linarith

private lemma fiberCond_snd_diffX_eq_diffZ0 {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Finite (E_Z t)]
    (P : PMF (DiffusionSpace T E_X E_Z)) (hP_mc : IsPMarkovChain P diffChain)
    (z : ∀ t : Fin (T + 1), E_Z t) (hz : P.map Prod.snd z ≠ 0)
    (hz0 : P.map (diffZ 0) (z 0) ≠ 0) :
    (P.fiberCond Prod.snd z hz).map diffX = (P.fiberCond (diffZ 0) (z 0) hz0).map diffX := by
  cases T with
  | zero =>
    rw [pmf_fiberCond_eq_of_preimage P (fun ω : DiffusionSpace 0 E_X E_Z ↦ ⟨fun h ↦ by
      rw [diffZ_def, h], fun h ↦ funext fun t ↦ by rw [Fin.fin_one_eq_zero t]; exact h⟩) hz hz0]
  | succ k =>
    have hfp := (isPMarkovChain_iff_future_past P diffChain).mp hP_mc 1 (by simp)
    let tailZ : DiffusionSpace (k + 1) E_X E_Z → (∀ t : Fin (k + 1), E_Z t.succ) :=
      fun ω t ↦ diffZ t.succ ω
    have h_fut : finsetProd (diffChain (T := k + 1) (E_X := E_X) (E_Z := E_Z))
        (Finset.univ.filter fun j : Fin (k + 3) ↦ (1 : Fin (k + 3)).val < j.val) =
        RVClass.ofFun tailZ := by
      ext ω₁ ω₂; rw [finsetProd_rvClass_rel, RVClass.ofFun_rel, Setoid.ker_def, funext_iff]
      refine ⟨fun h t ↦ ?_, fun h j hj ↦ ?_⟩
      · have ht := h t.succ.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        rwa [diffChain_succ, RVClass.ofFun_rel, Setoid.ker_def] at ht
      · have hj1 : 1 < j.val := by simpa [Fin.val_one] using (Finset.mem_filter.mp hj).2
        obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne (by omega : j.val ≠ 0))
        obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr
          (Fin.ne_of_val_ne (by simp only [Fin.val_succ] at hj1; omega : s.val ≠ 0))
        rw [diffChain_succ, RVClass.ofFun_rel, Setoid.ker_def]; exact h t
    have h_past : finsetProd (diffChain (T := k + 1) (E_X := E_X) (E_Z := E_Z))
        (Finset.univ.filter fun j : Fin (k + 3) ↦ j.val < (1 : Fin (k + 3)).val) =
        RVClass.ofFun diffX := by
      have hfilt : (Finset.univ.filter fun j : Fin (k + 3) ↦
          j.val < (1 : Fin (k + 3)).val) = {0} := Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]
        have h1 : (1 : Fin (k + 3)).val = 1 := Fin.val_one _; omega
      rw [hfilt, finsetProd_singleton, diffChain_zero]
    rw [h_fut, h_past, show (1 : Fin (k + 3)) = Fin.succ 0 from rfl,
      diffChain_succ, pIndep_ofFun_iff] at hfp
    have hiff : ∀ ω : DiffusionSpace (k + 1) E_X E_Z,
        ω.2 = z ↔ (tailZ ω, diffZ 0 ω) = (fun t : Fin (k + 1) ↦ z t.succ, z 0) := fun ω ↦
      ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun s ↦ by
        cases s using Fin.cases with
        | zero => exact (Prod.ext_iff.mp h).2
        | succ t => exact congrFun (Prod.ext_iff.mp h).1 t⟩
    have htz : P.map (fun ω ↦ (tailZ ω, diffZ 0 ω)) (fun t ↦ z t.succ, z 0) ≠ 0 := by
      rwa [← pmf_map_eq_of_preimage P hiff]
    rw [pmf_fiberCond_eq_of_preimage P hiff hz htz]
    exact PMF.ext fun a ↦ (pIndepFun_iff_fiberCond_eq P diffX tailZ (diffZ 0)).mp hfp.symm
      (fun t ↦ z t.succ) (z 0) htz hz0 a

private lemma huMeasure_kl_diffusion_decomp {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Fintype (E_Z t)]
    (Q P : PMF (DiffusionSpace T E_X E_Z))
    (hQ_mc : IsPMarkovChain Q diffChain) (hP_mc : IsPMarkovChain P diffChain)
    (x : E_X) (hx : Q.map diffX x ≠ 0) (h_ac : IsACPMF (Q.fiberCond diffX x hx) P) :
    let Qx := Q.fiberCond diffX x hx
    let tAC : { t : PMFTuple (DiffusionSpace T E_X E_Z) 1 // t ∈ acSet _ 1 } :=
      ⟨(Qx, ![P]), fun k ↦ by fin_cases k; exact h_ac⟩
    klFun (RVClass.ofFun (Prod.snd : DiffusionSpace T E_X E_Z → _)) tAC =
      klFun (RVClass.ofFun (diffZ (Fin.last T))) tAC +
        ∑ t : Fin T, ∑ z_next : E_Z t.succ,
          if hzn : Qx.map (diffZ t.succ) z_next ≠ 0 then
            (Qx.map (diffZ t.succ) z_next).toReal *
              InformationTheory.discreteKLDiv
                (fun z_prev ↦ ((Qx.fiberCond (diffZ t.succ) z_next hzn).map
                  (diffZ t.castSucc) z_prev).toReal)
                (fun z_prev ↦ ((P.fiberCond (diffZ t.succ) z_next
                  (h_ac.map_ne_zero _ _ hzn)).map (diffZ t.castSucc) z_prev).toReal)
          else 0 := by
  have _ : Fintype E_X := Fintype.ofFinite E_X
  let Qx := Q.fiberCond diffX x hx
  let tAC : { t : PMFTuple (DiffusionSpace T E_X E_Z) 1 // t ∈ acSet _ 1 } :=
    ⟨(Qx, ![P]), fun k ↦ by fin_cases k; exact h_ac⟩
  let dc := diffChain (T := T) (E_X := E_X) (E_Z := E_Z)
  let R := mrfProp (SimpleGraph.pathGraph (T + 2)) dc 1
  have hR := isStableProp_mrfProp (SimpleGraph.pathGraph (T + 2)) dc 1
  let _ := restrictedDistribMulAction hR; let F := restrictFun (x := dc) R klFun
  let X := rvSubmonoid_gen dc
  have hF_cr : IsChainRule F := restrictFun_isChainRule hR klFun_chainRule
  have hidem := isIdempotentElem_rvSubmonoid dc
  have h_nonint := (isFMarkovChain_iff_non_interval hF_cr hidem X).mp
    ((isSeparoidMarkovChain_iff_isSeparoidMRF (isSeparoid_fIndep hF_cr hidem) X).mpr
      (isFMRF_restrictFun_klFun (SimpleGraph.pathGraph (T + 2)) dc hR fun _ _ h ↦ h))
  let S_lat : Finset (Fin (T + 2)) := Finset.univ.image Fin.succ
  have hprod_snd : finsetProd dc S_lat =
      RVClass.ofFun (Prod.snd : DiffusionSpace T E_X E_Z → _) := by
    ext ω₁ ω₂; rw [finsetProd_rvClass_rel, RVClass.ofFun_rel, Setoid.ker_def, funext_iff]
    simp only [S_lat, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact forall_congr' fun t ↦ by
      change (diffChain t.succ).rel ω₁ ω₂ ↔ ω₁.2 t = ω₂.2 t
      rw [diffChain_succ, RVClass.ofFun_rel, Setoid.ker_def]; rfl
  have hI_eq : ∀ A : Set (Atom (T + 2)),
      huMeasure F X A = huMeasure F X (A ∩ { p | IsIntervalFinset p.supp }) := fun A ↦ by
    have hdiff : huMeasure F X (A \ (A ∩ { p | IsIntervalFinset p.supp })) = 0 := by
      rw [huMeasure_eq_sum_atoms]; refine Finset.sum_eq_zero fun p hp ↦ h_nonint p ?_
      have hp' := (Set.toFinite _).mem_toFinset.mp hp
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and] at hp'
      exact hp'.2 hp'.1
    have hs := (huMeasure_isGroupValuedMeasure F X).sdiff
      (Set.inter_subset_left : A ∩ { p | IsIntervalFinset p.supp } ⊆ A)
    rw [hdiff] at hs; exact sub_eq_zero.mp hs.symm
  let I_set : Set (Atom (T + 2)) := { p | IsIntervalFinset p.supp }
  let B_last : Set (Atom (T + 2)) := disk (Fin.last T).succ ∩ I_set
  let B (s : Fin T) : Set (Atom (T + 2)) := (disk s.castSucc.succ \ disk s.succ.succ) ∩ I_set
  have hB_upper : ∀ s : Fin T, ∀ p ∈ B s, ∀ u : Fin (T + 2), s.succ.succ ≤ u → u ∉ p.supp :=
    fun s p hp u hu hup ↦ hp.1.2 (hp.2 s.castSucc.succ s.succ.succ u hp.1.1 hup
      (Fin.le_def.mpr (by simp)) hu)
  have hpart : unionDisk S_lat ∩ I_set = B_last ∪ ⋃ s : Fin T, B s := by
    ext p; constructor
    · rintro ⟨hpU, hpI⟩
      obtain ⟨i, hiS, hip⟩ := mem_unionDisk_iff.mp hpU
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hiS
      let b := p.supp.max' p.nonempty
      have hb_pos : 1 ≤ b.val :=
        Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Fin.succ_pos t) (Finset.le_max' p.supp t.succ hip))
      rcases eq_or_lt_of_le (Fin.le_last b) with hlast | hlt
      · exact Or.inl ⟨(show b = (Fin.last T).succ from Fin.ext (by simp [hlast])) ▸
          Finset.max'_mem p.supp p.nonempty, hpI⟩
      · let s : Fin T := ⟨b.val - 1, by simp [Fin.lt_def] at hlt; omega⟩
        have hsc : s.castSucc.succ = b := Fin.ext (by simp [s]; omega)
        exact Or.inr (Set.mem_iUnion.mpr ⟨s, ⟨⟨hsc ▸ Finset.max'_mem p.supp p.nonempty, fun hmem ↦
          by have hle : s.succ.succ ≤ b := Finset.le_max' p.supp s.succ.succ hmem
             rw [← hsc, Fin.le_def] at hle; simp only [Fin.val_succ, Fin.val_castSucc] at hle
             omega⟩, hpI⟩⟩)
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨mem_unionDisk_iff.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), h1⟩, h2⟩
      · obtain ⟨s, h1, h2⟩ := Set.mem_iUnion.mp h
        exact ⟨mem_unionDisk_iff.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), h1.1⟩, h2⟩
  have hdisj_last : Disjoint B_last (⋃ s : Fin T, B s) := Set.disjoint_iUnion_right.mpr fun s ↦
    Set.disjoint_left.mpr fun p hpL hpB ↦
      hB_upper s p hpB (Fin.last T).succ (Fin.le_def.mpr (by simp)) hpL.1
  have hdisj_B : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint B :=
    fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hB_upper s₁ p hp1 s₂.castSucc.succ
          (Fin.le_def.mpr (Nat.succ_le_succ (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))) hp2.1.1
      · exact hB_upper s₂ p hp2 s₁.castSucc.succ
          (Fin.le_def.mpr (Nat.succ_le_succ (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))) hp1.1.1
  have h_hu_decomp : huMeasure F X (unionDisk S_lat) =
      F (X (Fin.last T).succ) + ∑ s : Fin T, X s.succ.succ • F (X s.castSucc.succ) := by
    have hbi : (⋃ s : Fin T, B s) = ⋃ s ∈ (Finset.univ : Finset (Fin T)), B s := by ext; simp
    rw [hI_eq (unionDisk S_lat), hpart, (huMeasure_isGroupValuedMeasure F X) hdisj_last, hbi,
      (huMeasure_isGroupValuedMeasure F X).finset_biUnion _ _ hdisj_B,
      ← hI_eq (disk (Fin.last T).succ), huMeasure_disk_eq hF_cr hidem X]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← hI_eq (disk s.castSucc.succ \ disk s.succ.succ),
      huMeasure_disk_sdiff_disk_eq hF_cr hidem X]
  have h_hu_lhs : huMeasure F X (unionDisk S_lat) = F (finsetProd X S_lat) := by
    have h := huMeasure_eq_iterCR hF_cr hidem X ∅ ![S_lat]
    have hinter : (⋂ k : Fin 1, unionDisk (![S_lat] k)) = unionDisk S_lat := by
      ext; simp only [Set.mem_iInter, Fin.forall_fin_one, Matrix.cons_val_zero]
    rwa [hinter, unionDisk_empty, Set.sdiff_empty, finsetProd_empty, one_smul, iterCR_zero] at h
  have hQx_mc : IsPMarkovChain Qx dc := by
    obtain ⟨ω₀, hω₀⟩ :=
      (PMF.mem_support_map_iff diffX Q x).mp (((Q.map diffX).mem_support_iff x).mpr hx)
    have hiff : ∀ ω, diffX ω = x ↔ (finsetProd dc {0}).proj ω =
        (finsetProd dc {0}).proj ω₀ := fun ω ↦ by
      rw [finsetProd_singleton, show dc 0 = diffChain 0 from rfl, diffChain_zero, RVClass.proj_def,
        Quotient.eq, RVClass.ofFun_rel, Setoid.ker_def, hω₀.2]
    have hq : Q.map (finsetProd dc {0}).proj ((finsetProd dc {0}).proj ω₀) ≠ 0 := by
      rwa [← pmf_map_eq_of_preimage Q hiff]
    rw [show Qx = Q.fiberCond (finsetProd dc {0}).proj _ hq from
      pmf_fiberCond_eq_of_preimage Q hiff hx hq]; exact hQ_mc.fiberCond {0} hq
  have ht_R : R tAC.1 := by
    dsimp only [R]; rw [mrfProp_iff, Fin.forall_fin_one, ← isPMarkovChain_iff_isPMRF,
      ← isPMarkovChain_iff_isPMRF]; exact ⟨hQx_mc, hP_mc⟩
  let tR : { t : PMFTuple (DiffusionSpace T E_X E_Z) 1 // t ∈ acSet _ 1 ∧ R t } :=
    ⟨tAC.1, tAC.2, ht_R⟩
  have heval := congrArg (fun f : RestrictedPMFFun (DiffusionSpace T E_X E_Z) 1 R ↦ f tR)
    (h_hu_lhs.symm.trans h_hu_decomp)
  rw [restrictedPMFFun_add_apply, restrictedPMFFun_sum_apply] at heval
  have hlhs_ev : F (finsetProd X S_lat) tR =
      klFun (RVClass.ofFun (Prod.snd : DiffusionSpace T E_X E_Z → _)) tAC := by
    change klFun (finsetProd X S_lat).1 tAC = _
    rw [show (finsetProd X S_lat).1 = finsetProd dc S_lat by simp [X, finsetProd_def], hprod_snd]
  have hrhs2_ev : ∀ s : Fin T, (X s.succ.succ • F (X s.castSucc.succ)) tR =
      ∑ z_next : E_Z s.succ, if hzn : Qx.map (diffZ s.succ) z_next ≠ 0 then
        (Qx.map (diffZ s.succ) z_next).toReal * InformationTheory.discreteKLDiv
          (fun z_prev ↦ ((Qx.fiberCond (diffZ s.succ) z_next hzn).map
            (diffZ s.castSucc) z_prev).toReal)
          (fun z_prev ↦ ((P.fiberCond (diffZ s.succ) z_next (h_ac.map_ne_zero _ _ hzn)).map
            (diffZ s.castSucc) z_prev).toReal) else 0 := fun s ↦ by
    have hact := restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg 1)
      (X s.succ.succ) (F (X s.castSucc.succ)) (klFun (RVClass.ofFun (diffZ s.castSucc))) rfl tR
    change (X s.succ.succ • F (X s.castSucc.succ)) tR = _ at hact
    rw [hact, rvSubmonoid_gen_coe, show dc s.succ.succ = diffChain s.succ.succ from rfl,
      diffChain_succ]
    change kernelAction (MultiplicativeKernel.avg 1) (RVClass.ofFun (diffZ s.succ))
      (klFun (RVClass.ofFun (diffZ s.castSucc))) tAC = _
    rw [kernelAction_ofFun]; refine Finset.sum_congr rfl fun z_next _ ↦ ?_
    by_cases hzn : Qx.map (diffZ s.succ) z_next = 0
    · rw [dite_eq_right (not_not.mpr hzn), dite_eq_right (not_not.mpr hzn)]
    · rw [dite_eq_left hzn, dite_eq_left hzn, MultiplicativeKernel.avg_apply,
        klFun_eq_discreteKLDiv, condTuple_fst, condTuple_snd]; rfl
  rw [hlhs_ev] at heval
  change klFun _ tAC = klFun (RVClass.ofFun (diffZ (Fin.last T))) tAC + _ at heval
  simpa only [hrhs2_ev] using heval

/-- **ELBO decomposition** (`pro:evidence_lower_bound`, part 2, `eq:elbo_criterion`). -/
theorem diffusion_elbo_eq_decomp {T : ℕ} {E_X : Type*} {E_Z : Fin (T + 1) → Type*}
    [Finite E_X] [∀ t, Fintype (E_Z t)]
    (Q P : PMF (DiffusionSpace T E_X E_Z))
    (hQ_mc : IsPMarkovChain Q diffChain) (hP_mc : IsPMarkovChain P diffChain)
    (x : E_X) (hx : Q.map diffX x ≠ 0)
    (h_term : (Q.fiberCond diffX x hx).map (diffZ (Fin.last T)) = P.map (diffZ (Fin.last T)))
    (h_ac : IsACPMF (Q.fiberCond diffX x hx) P) :
    diffusionElbo Q P x hx =
      (∑ z₀ : E_Z 0, if hz₀ : P.map (diffZ 0) z₀ ≠ 0 then
        ((Q.fiberCond diffX x hx).map (diffZ 0) z₀).toReal *
          Real.log ((P.fiberCond (diffZ 0) z₀ hz₀).map diffX x).toReal else 0) -
      ∑ t : Fin T, ∑ z_next : E_Z t.succ,
        if hzn : (Q.fiberCond diffX x hx).map (diffZ t.succ) z_next ≠ 0 then
          ((Q.fiberCond diffX x hx).map (diffZ t.succ) z_next).toReal *
            InformationTheory.discreteKLDiv
              (fun z_prev ↦ (((Q.fiberCond diffX x hx).fiberCond (diffZ t.succ)
                z_next hzn).map (diffZ t.castSucc) z_prev).toReal)
              (fun z_prev ↦ ((P.fiberCond (diffZ t.succ) z_next
                (h_ac.map_ne_zero _ _ hzn)).map (diffZ t.castSucc) z_prev).toReal)
        else 0 := by
  classical
  have _ : Finite (DiffusionSpace T E_X E_Z) := inferInstance
  let Qx := Q.fiberCond diffX x hx
  have hsplit : ∀ z : ∀ t : Fin (T + 1), E_Z t,
      (Qx.map Prod.snd z).toReal * Real.log ((P (x, z)).toReal / (Qx.map Prod.snd z).toReal) =
        (if hz₀ : P.map (diffZ 0) (z 0) ≠ 0 then (Qx.map Prod.snd z).toReal *
            Real.log ((P.fiberCond (diffZ 0) (z 0) hz₀).map diffX x).toReal else 0) -
        (Qx.map Prod.snd z).toReal *
          Real.log ((Qx.map Prod.snd z).toReal / (P.map Prod.snd z).toReal) := fun z ↦ by
    by_cases hzQ : Qx.map Prod.snd z = 0
    · simp [hzQ]
    · have hP_xz := fiberCond_diffX_snd_ne_zero h_ac hzQ
      have hzP : P.map Prod.snd z ≠ 0 := by simpa using pmf_map_ne_zero P Prod.snd hP_xz
      have hz0P : P.map (diffZ 0) (z 0) ≠ 0 := by
        simpa [diffZ] using pmf_map_ne_zero P (diffZ 0) hP_xz
      have hP_mul : P (x, z) =
          (P.fiberCond (diffZ 0) (z 0) hz0P).map diffX x * P.map Prod.snd z := by
        rw [← fiberCond_snd_diffX_eq_diffZ0 P hP_mc z hzP hz0P,
          fiberCond_snd_map_diffX_apply P z hzP x,
          ENNReal.div_mul_cancel hzP ((P.map Prod.snd).apply_ne_top z)]
      have hdec_ne : (P.fiberCond (diffZ 0) (z 0) hz0P).map diffX x ≠ 0 :=
        fun h0 ↦ hP_xz (by rw [hP_mul, h0, zero_mul])
      have hlog : Real.log ((P.map Prod.snd z).toReal / (Qx.map Prod.snd z).toReal) =
          -Real.log ((Qx.map Prod.snd z).toReal / (P.map Prod.snd z).toReal) := by
        rw [← Real.log_inv, inv_div]
      rw [dite_eq_left hz0P, hP_mul, ENNReal.toReal_mul, mul_div_assoc,
        Real.log_mul (ENNReal.toReal_pos hdec_ne (PMF.apply_ne_top _ _)).ne'
          (div_pos (ENNReal.toReal_pos hzP ((P.map Prod.snd).apply_ne_top z))
            (ENNReal.toReal_pos hzQ ((Qx.map Prod.snd).apply_ne_top z))).ne', hlog]; ring
  rw [diffusionElbo_def]
  change (∑ z : ∀ t : Fin (T + 1), E_Z t,
      (Qx.map Prod.snd z).toReal * Real.log ((P (x, z)).toReal / (Qx.map Prod.snd z).toReal)) = _
  simp_rw [hsplit, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum]
  have hdec_sum : (∑ z : ∀ t : Fin (T + 1), E_Z t, if hz₀ : P.map (diffZ 0) (z 0) ≠ 0 then
      (Qx.map Prod.snd z).toReal *
        Real.log ((P.fiberCond (diffZ 0) (z 0) hz₀).map diffX x).toReal else 0) =
      ∑ z₀ : E_Z 0, if hz₀ : P.map (diffZ 0) z₀ ≠ 0 then
        (Qx.map (diffZ 0) z₀).toReal *
          Real.log ((P.fiberCond (diffZ 0) z₀ hz₀).map diffX x).toReal else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun z : ∀ t : Fin (T + 1), E_Z t ↦ z 0) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    by_cases hz₀ : P.map (diffZ 0) z₀ = 0
    · rw [dite_eq_right (not_not.mpr hz₀)]
      exact Finset.sum_eq_zero fun z hz ↦
        dite_eq_right (not_not.mpr ((Finset.mem_filter.mp hz).2 ▸ hz₀))
    · have hcomp : (Qx.map (diffZ 0) z₀).toReal =
          ∑ z ∈ Finset.univ.filter fun z : ∀ t : Fin (T + 1), E_Z t ↦ z 0 = z₀,
            (Qx.map Prod.snd z).toReal := by
        rw [show Qx.map (diffZ 0) z₀ = (Qx.map Prod.snd).map (fun z ↦ z 0) z₀ from by
            rw [PMF.map_comp]; rfl, PMF.map_apply, tsum_fintype,
          ← ENNReal.toReal_sum fun z _ ↦ (Qx.map Prod.snd).apply_ne_top z, ← Finset.sum_filter]
        exact congrArg ENNReal.toReal (Finset.sum_congr (by ext z; simp [eq_comm]) fun _ _ ↦ rfl)
      rw [dite_eq_left hz₀, hcomp, Finset.sum_mul]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzz : z 0 = z₀ := (Finset.mem_filter.mp hz).2; subst hzz; exact dite_eq_left hz₀
  let tAC : { t : PMFTuple (DiffusionSpace T E_X E_Z) 1 // t ∈ acSet _ 1 } :=
    ⟨(Qx, ![P]), fun k ↦ by fin_cases k; exact h_ac⟩
  have hterm_kl : klFun (RVClass.ofFun (diffZ (Fin.last T))) tAC = 0 := by
    rw [klFun_eq_discreteKLDiv]; dsimp only [tAC, Matrix.cons_val_zero]
    rw [h_term, InformationTheory.discreteKLDiv_self]
  rw [hdec_sum, show InformationTheory.discreteKLDiv (fun z ↦ (Qx.map Prod.snd z).toReal)
      (fun z ↦ (P.map Prod.snd z).toReal) = klFun (RVClass.ofFun Prod.snd) tAC from
    (klFun_eq_discreteKLDiv Prod.snd tAC).symm,
    huMeasure_kl_diffusion_decomp Q P hQ_mc hP_mc x hx h_ac, hterm_kl, zero_add]

/-- Joint intended-domain witness showing all hypotheses of `diffusion_elbo_eq_decomp` are
jointly satisfiable by explicit forward/reverse diffusion distributions on `Bool`. -/
theorem exists_diffusion_elbo_witness :
    ∃ (T : ℕ) (E_X : Type) (E_Z : Fin (T + 1) → Type)
      (_ : Fintype E_X) (_ : ∀ t, Fintype (E_Z t))
      (Q P : PMF (DiffusionSpace T E_X E_Z)) (x : E_X) (hx : Q.map diffX x ≠ 0),
      IsPMarkovChain Q diffChain ∧ IsPMarkovChain P diffChain ∧
      (Q.fiberCond diffX x hx).map (diffZ (Fin.last T)) = P.map (diffZ (Fin.last T)) ∧
      IsACPMF (Q.fiberCond diffX x hx) P := by
  let Q := diffusionForwardPMF (T := 0) (E_X := Bool) (E_Z := fun _ ↦ Bool)
    (PMF.uniformFintype Bool) (fun _ ↦ PMF.uniformFintype Bool) (fun t : Fin 0 ↦ Fin.elim0 t)
  let P := diffusionReversePMF (T := 0) (E_X := Bool) (E_Z := fun _ ↦ Bool)
    (PMF.uniformFintype Bool) (fun t : Fin 0 ↦ Fin.elim0 t) (fun _ ↦ PMF.uniformFintype Bool)
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [← h4, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hP_val : ∀ ω, P ω = 4⁻¹ := fun _ ↦ by simp [P, h4]
  have hQ_val : ∀ ω, Q ω = 4⁻¹ := fun _ ↦ by simp [Q, h4]
  have hx : Q.map diffX true ≠ 0 :=
    pmf_map_ne_zero Q diffX (ω := (true, fun _ ↦ true)) (by rw [hQ_val]; norm_num)
  have h_ac : IsACPMF (Q.fiberCond diffX true hx) P := fun ω hP0 ↦ by
    rw [hP_val ω] at hP0; norm_num at hP0
  have h_term : (Q.fiberCond diffX true hx).map (diffZ (Fin.last 0)) =
      P.map (diffZ (Fin.last 0)) := by
    have hQx_map : Q.map diffX true = 2⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]; simp only [diffX]
      rw [Finset.sum_eq_single true
        (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb]) (by simp)]
      simp [hQ_val, h24]
    have hS : ∀ (R : PMF (DiffusionSpace 0 Bool fun _ ↦ Bool)), (∀ ω, R ω = 4⁻¹) →
        ∀ b z0, (∑ x : ∀ _ : Fin 1, Bool,
          if z0 = diffZ (Fin.last 0) (b, x) then R (b, x) else 0) = 4⁻¹ := fun R hR b z0 ↦ by
      rw [Finset.sum_eq_single (fun _ ↦ z0) (fun x _ hx0 ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (funext fun t ↦ by rw [Fin.fin_one_eq_zero t]; exact h.symm) hx0) (by simp)]
      simp [diffZ, hR]
    ext z0
    rw [fiberCond_map_apply, hQx_map, PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single true
        (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [diffX, Ne.symm hb]) (by simp)]
    simp_rw [diffX, Prod.mk.injEq, true_and, hS Q hQ_val true z0, hS P hP_val _ z0]
    rw [Fintype.sum_bool, ← two_mul, h24, ENNReal.div_eq_inv_mul, inv_inv, h24]
  exact ⟨0, Bool, fun _ ↦ Bool, inferInstance, fun _ ↦ inferInstance, Q, P, true, hx,
    diffusionForwardPMF_isPMarkovChain _ _ _, diffusionReversePMF_isPMarkovChain _ _ _,
    h_term, h_ac⟩

end DiffusionModels

end Papers.arxiv_2407_02134
