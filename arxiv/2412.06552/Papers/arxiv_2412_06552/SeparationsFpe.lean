module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Discrepancy
public import Papers.arxiv_2412_06552.FirstOneSearch
public import Papers.arxiv_2412_06552.SkewMeasure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Between Skew Complexity and Product-Distributional Complexity (`FPE_n`)

Formalization of Section 8 of `arXiv:2412.06552` (`claim:disc_lb` and `theorem:separation_1`):
the `2n`-bit Find-First-One Pointer-Evaluation function `FPE_n(x, y) = y_{FO(x)}` under the product
distribution `μ = Ber(1/√n)^n × Ber(1/2)^n` satisfies:

* `S_0(FPE_n, μ) ≤ 5 = O(1)` (via left-to-right querying of `x` followed by `y_i`),
* `disc(FPE_n, μ) ≥ (1/2) log₂ n - 1 = Ω(log n)` (`claim:disc_lb`),
* `disc(FPE_n, μ) ≤ (1/2) log₂ n + 1 = O(log n)`, and
* `D^×(FPE_n) ≤ R_{1/3}(FPE_n) ≤ 24 * (log₂(n + 2) + log₂ 3 + 3) + 1 = O(log n)`
  (via `amplification_trick`).

## Main definitions

* `fpeFun`: the `2n`-bit Boolean function `FPE_n : (Fin n ⊕ Fin n → ZMod 2) → Bool`.
* `fpeDist`: the hard product distribution `Ber(1/√n)^n × Ber(1/2)^n`.
* `fpeLeftToRightTree`: deterministic parity tree certifying `S_0(FPE_n, μ) = O(1)`.

## Main results

* `fpe_skew_le`: `skewComplexity 0 (fpeFun n hn) (fpeDist n hn) ≤ 5` for `n ≥ 4`.
* `fpe_disc_lb`: `(1 / 2) * Real.logb 2 n - 1 ≤ discDist (fpeFun n hn) (fpeDist n hn)`
  (`claim:disc_lb`).
* `fpe_prodDist_le`: `prodDistComplexity (1 / 3) (fpeFun n hn) ≤ R_{1/3}(FPE_n) ≤ O(log n)`.
* `separation_skew_vs_prodDist`: `theorem:separation_1`.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section FpeSeparation

/-! ### Definition of `FPE_n` and Hard Product Distribution `μ` -/

/-- Index `FO(x) ∈ Fin n`: the first `i` with `x i = 1`, or `⟨0, hn⟩` if `x = 0`. -/
@[expose] def fpeIndex (n : ℕ) (hn : 0 < n) (x : Fin n → ZMod 2) : Fin n :=
  (firstOne n x).getD ⟨0, hn⟩

/-- The `2n`-bit Boolean function `FPE_n(x, y) = y_{FO(x)}`. -/
@[expose] def fpeFun (n : ℕ) (hn : 0 < n) (xy : (Fin n ⊕ Fin n) → ZMod 2) : Bool :=
  decide (xy (Sum.inr (fpeIndex n hn (xy ∘ Sum.inl))) = 1)

/-- Hard product distribution `μ = Ber(1/√n)^n × Ber(1/2)^n` on `Fin n ⊕ Fin n → ZMod 2`. -/
noncomputable def fpeDist (n : ℕ) (hn : 0 < n) : PMF ((Fin n ⊕ Fin n) → ZMod 2) :=
  PMF.pi fun p =>
    match p with
    | Sum.inl _ =>
      bernoulliZMod2 (⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ : ℝ≥0) (by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn1
        exact_mod_cast inv_le_one_of_one_le₀ h1)
    | Sum.inr _ => bernoulliZMod2 (1 / 2) (by norm_num)

theorem isProductDist_fpeDist (n : ℕ) (hn : 0 < n) : IsProductDist (fpeDist n hn) :=
  ⟨_, rfl⟩

theorem isZeroBiased_fpeDist (n : ℕ) (hn : 4 ≤ n) : IsZeroBiased (fpeDist n (by omega)) := by
  intro p
  have hmarg : ((fpeDist n (by omega)).map (fun z => z p) 1).toReal ≤ 1 / 2 := by
    rw [fpeDist, map_eval_pi]
    cases p with
    | inl i =>
      dsimp only
      have h1 : (bernoulliZMod2 (⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ : ℝ≥0) (by
          have h1' : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn1
          exact_mod_cast inv_le_one_of_one_le₀ h1') 1).toReal = (Real.sqrt (n : ℝ))⁻¹ :=
        bernoulliZMod2_one_toReal _ _
      change (bernoulliZMod2 (⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ : ℝ≥0) _ 1).toReal ≤ 1 / 2
      rw [h1]
      have h2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have hn4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn4
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    | inr j =>
      dsimp only
      rw [bernoulliZMod2_one_toReal]
      norm_num
  have hsum : ((fpeDist n (by omega)).map (fun z => z p) 0).toReal +
      ((fpeDist n (by omega)).map (fun z => z p) 1).toReal = 1 := by
    have h := PMF.sum_toReal ((fpeDist n (by omega)).map fun z => z p)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  linarith

/-! ### Upper Bound on `S_0(FPE_n, μ)` via Left-to-Right Query Tree -/

/-- Recursive left-to-right deterministic parity tree for `FPE_n`, starting from index `k`. -/
def fpeLeftToRightAux (n : ℕ) (hn : 0 < n) : ℕ → ParityTree (Fin n ⊕ Fin n) Bool
  | 0 => ParityTree.node (Pi.single (Sum.inr ⟨0, hn⟩) 1) (.leaf false) (.leaf true)
  | k + 1 =>
    if hk : n - 1 - k < n then
      ParityTree.node (Pi.single (Sum.inl ⟨n - 1 - k, hk⟩) 1)
        (fpeLeftToRightAux n hn k)
        (ParityTree.node (Pi.single (Sum.inr ⟨n - 1 - k, hk⟩) 1) (.leaf false) (.leaf true))
    else
      ParityTree.node (Pi.single (Sum.inr ⟨0, hn⟩) 1) (.leaf false) (.leaf true)

/-- Left-to-right deterministic parity decision tree computing `FPE_n` with `0` error. -/
def fpeLeftToRightTree (n : ℕ) (hn : 0 < n) : ParityTree (Fin n ⊕ Fin n) Bool :=
  fpeLeftToRightAux n hn n

private theorem fpeLeftToRightAux_eval (n : ℕ) (hn : 0 < n) (xy : (Fin n ⊕ Fin n) → ZMod 2) :
    ∀ k : ℕ, k ≤ n →
      (∀ j : Fin n, (j : ℕ) < n - k → xy (Sum.inl j) = 0) →
      (fpeLeftToRightAux n hn k).eval xy = fpeFun n hn xy := by
  intro k
  induction k with
  | zero =>
    intro _ hall0
    have hnone : firstOne n (xy ∘ Sum.inl) = none :=
      firstOne_eq_none_iff.mpr fun j => hall0 j (by omega)
    have hidx : fpeIndex n hn (xy ∘ Sum.inl) = ⟨0, hn⟩ := by simp [fpeIndex, hnone]
    simp only [fpeLeftToRightAux, ParityTree.eval_node, single_dotProduct, one_mul,
      ParityTree.eval_leaf, fpeFun, hidx]
    rcases zmod2_eq_zero_or_one (xy (Sum.inr ⟨0, hn⟩)) with h | h <;> simp [h]
  | succ k ih =>
    intro hk hall0
    have hlt : n - 1 - k < n := by omega
    simp only [fpeLeftToRightAux, hlt, ↓reduceDIte, ParityTree.eval_node, single_dotProduct,
      one_mul]
    set idx : Fin n := ⟨n - 1 - k, hlt⟩
    rcases zmod2_eq_zero_or_one (xy (Sum.inl idx)) with h0 | h1
    · simp only [h0, ↓reduceIte]
      apply ih (by omega)
      intro j hj
      by_cases hjlt : (j : ℕ) < n - (k + 1)
      · exact hall0 j hjlt
      · have hjeq : j = idx := Fin.ext (by dsimp only [idx]; omega)
        rw [hjeq]; exact h0
    · have hne0 : xy (Sum.inl idx) ≠ 0 := by rw [h1]; decide
      simp only [hne0, ↓reduceIte, ParityTree.eval_leaf]
      have hfirst : firstOne n (xy ∘ Sum.inl) = some idx := by
        rw [firstOne_eq_some_iff]
        refine ⟨h1, fun j hj => hall0 j ?_⟩
        change (j : ℕ) < n - 1 - k at hj
        omega
      have hidx : fpeIndex n hn (xy ∘ Sum.inl) = idx := by simp [fpeIndex, hfirst]
      rw [fpeFun, hidx]
      rcases zmod2_eq_zero_or_one (xy (Sum.inr idx)) with hy | hy <;> simp [hy]

theorem fpeLeftToRightTree_computes (n : ℕ) (hn : 0 < n) :
    (fpeLeftToRightTree n hn).Computes (fpeFun n hn) := fun xy =>
  fpeLeftToRightAux_eval n hn xy n le_rfl (fun _ hj => by omega)

/-- Path queries made by `fpeLeftToRightAux` are standard basis vectors in the scanned prefix plus
at most one `y`-query. -/
private theorem fpeLeftToRightAux_queries_bound (n : ℕ) (hn : 0 < n)
    (_ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2) :
    ∀ k : ℕ, k ≤ n →
      (∀ j : Fin n, (j : ℕ) < n - k → xy (Sum.inl j) = 0) →
      (pathQuerySet (fpeLeftToRightAux n hn k) xy) ⊆
        (Set.image (fun j : Fin n => Pi.single (Sum.inl j) (1 : ZMod 2))
          {j : Fin n | n - k ≤ (j : ℕ) ∧ (j : ℕ) ≤ (fpeIndex n hn (xy ∘ Sum.inl) : ℕ) ∨
            firstOne n (xy ∘ Sum.inl) = none ∧ n - k ≤ (j : ℕ)}) ∪
        {Pi.single (Sum.inr (fpeIndex n hn (xy ∘ Sum.inl))) (1 : ZMod 2)} := by
  intro k
  induction k with
  | zero =>
    intro _ hall0
    have hnone : firstOne n (xy ∘ Sum.inl) = none :=
      firstOne_eq_none_iff.mpr fun j => hall0 j (by omega)
    have hidx : fpeIndex n hn (xy ∘ Sum.inl) = ⟨0, hn⟩ := by simp [fpeIndex, hnone]
    intro v hv
    simp only [fpeLeftToRightAux, pathQuerySet_node, pathQuerySet_leaf, single_dotProduct, one_mul,
      Set.mem_insert_iff] at hv
    rcases hv with rfl | hv'
    · exact Or.inr (by simp [hidx])
    · split_ifs at hv' <;> simp at hv'
  | succ k ih =>
    intro hk hall0
    have hlt : n - 1 - k < n := by omega
    set idx : Fin n := ⟨n - 1 - k, hlt⟩
    intro v hv
    simp only [fpeLeftToRightAux, hlt, ↓reduceDIte, pathQuerySet_node, pathQuerySet_leaf,
      single_dotProduct, one_mul, Set.mem_insert_iff] at hv
    rcases zmod2_eq_zero_or_one (xy (Sum.inl idx)) with h0 | h1
    · rcases hv with rfl | hv'
      · left
        refine ⟨idx, ?_, rfl⟩
        by_cases hnone : firstOne n (xy ∘ Sum.inl) = none
        · right; exact ⟨hnone, by dsimp only [idx]; omega⟩
        · left
          obtain ⟨i_star, hi_star⟩ := Option.ne_none_iff_exists'.mp hnone
          have hidx_eq : fpeIndex n hn (xy ∘ Sum.inl) = i_star := by simp [fpeIndex, hi_star]
          have hi_star1 : xy (Sum.inl i_star) = 1 := (firstOne_eq_some_iff.mp hi_star).1
          have hge : (idx : ℕ) ≤ (i_star : ℕ) := by
            by_contra! hlt'
            have h0' : xy (Sum.inl i_star) = 0 := by
              by_cases h1' : (i_star : ℕ) < n - (k + 1)
              · exact hall0 i_star h1'
              · have hidx_v : (idx : ℕ) = n - 1 - k := rfl
                have heq : i_star = idx := Fin.ext (by omega)
                rw [heq]; exact h0
            rw [h0'] at hi_star1
            exact (by decide : (0 : ZMod 2) ≠ 1) hi_star1
          rw [hidx_eq]
          exact ⟨by dsimp only [idx]; omega, hge⟩
      · have h0' : xy (Sum.inl ⟨n - 1 - k, hlt⟩) = 0 := h0
        simp only [h0', ↓reduceIte] at hv'
        have hall' : ∀ j : Fin n, (j : ℕ) < n - k → xy (Sum.inl j) = 0 := fun j hj => by
          by_cases h1' : (j : ℕ) < n - (k + 1)
          · exact hall0 j h1'
          · have hidx_v : (idx : ℕ) = n - 1 - k := rfl
            have heq : j = idx := Fin.ext (by omega)
            rw [heq]; exact h0
        rcases ih (by omega) hall' hv' with ⟨j, hj, rfl⟩ | hr
        · left
          refine ⟨j, ?_, rfl⟩
          rcases hj with ⟨h1', h2'⟩ | ⟨hn', h1'⟩
          · exact Or.inl ⟨by omega, h2'⟩
          · exact Or.inr ⟨hn', by omega⟩
        · exact Or.inr hr
    · have hne0 : xy (Sum.inl idx) ≠ 0 := by rw [h1]; decide
      have hfirst : firstOne n (xy ∘ Sum.inl) = some idx := by
        rw [firstOne_eq_some_iff]
        refine ⟨h1, fun j hj => hall0 j ?_⟩
        change (j : ℕ) < n - 1 - k at hj
        omega
      have hidx_eq : fpeIndex n hn (xy ∘ Sum.inl) = idx := by simp [fpeIndex, hfirst]
      rcases hv with rfl | hv'
      · left; exact ⟨idx, Or.inl ⟨by dsimp only [idx]; omega, by rw [hidx_eq]⟩, rfl⟩
      · have hne0' : xy (Sum.inl ⟨n - 1 - k, hlt⟩) ≠ 0 := hne0
        simp only [hne0', ↓reduceIte, Set.mem_insert_iff] at hv'
        rcases hv' with rfl | hv''
        · exact Or.inr (by simp [hidx_eq, idx])
        · split_ifs at hv'' <;> simp at hv''

/-- Upper bound on the skew complexity of `FPE_n`: `S_0(FPE_n, μ) ≤ 5` for `n ≥ 4`. -/
theorem fpe_skew_le (n : ℕ) (hn : 4 ≤ n) :
    skewComplexity 0 (fpeFun n (by omega)) (fpeDist n (by omega)) ≤ 5 := by
  classical
  have hn0 : 0 < n := by omega
  set μ := fpeDist n hn0
  set T := fpeLeftToRightTree n hn0
  have hzb : IsZeroBiased μ := isZeroBiased_fpeDist n hn
  have herr : (RandParityTree.pure T).errProb μ (fpeFun n hn0) ≤ 0 := by
    rw [RandParityTree.errProb_pure,
      T.errProb_eq_zero_of_computes (fpeLeftToRightTree_computes n hn0)]
  refine (skewComplexity_le_skewAvgCost herr).trans ?_
  have hsupp_pure : (RandParityTree.pure T).supportFinset = {T} := by
    ext T'; simp [RandParityTree.mem_supportFinset, RandParityTree.toPMF_pure]
  rw [skewAvgCost_eq_of_isZeroBiased _ hzb, skewAvgCostZBRand_eq, hsupp_pure,
    Finset.sum_singleton, RandParityTree.toPMF_pure, PMF.pure_apply_self, ENNReal.toReal_one,
    one_mul]
  -- Rewrite `skewAvgCostZB` as expectation over `xy ~ μ` and `ρ ~ condPartialFixing`
  -- Easier: use `bind_randPartialFixing_uniformSubcubeDist` in reverse? Directly bound for each
  -- `(ρ, xy)`:
  have hpoint : ∀ (ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2),
      xy ∈ fixSubcube ρ →
      ((pruneWithFixing ρ T).queriesMade xy : ℝ) ≤
        if firstOne n (xy ∘ Sum.inl) = none then (n : ℝ) + 1
        else
          (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
              (j : ℕ) < (fpeIndex n hn0 (xy ∘ Sum.inl) : ℕ)),
            if ρ (Sum.inl j) = .star then (1 : ℝ) else 0) + 2 := by
    intro ρ xy hxy
    rw [queriesMade_pruneWithFixing_eq_finrank T hxy]
    have hsub := fpeLeftToRightAux_queries_bound n hn0 ρ xy n le_rfl (fun _ hj => by omega)
    by_cases hnone : firstOne n (xy ∘ Sum.inl) = none
    · simp only [hnone, ↓reduceIte]
      have hcard_le : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T xy)) ≤ n + 1 := by
        let Sset : Finset ((Fin n ⊕ Fin n) → ZMod 2) :=
          insert (maskByFixing ρ (Pi.single (Sum.inr (fpeIndex n hn0 (xy ∘ Sum.inl))) 1))
            (Finset.univ.image fun j : Fin n => maskByFixing ρ (Pi.single (Sum.inl j) 1))
        have hsub_S : maskByFixing ρ '' pathQuerySet T xy ⊆ (Sset : Set _) := by
          rintro _ ⟨v, hv, rfl⟩
          rcases hsub hv with ⟨j, _, rfl⟩ | hv'
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
          · rw [Set.mem_singleton_iff.mp hv']
            exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        calc
          Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T xy))
            ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Sset : Set _)) :=
                Submodule.finrank_mono (Submodule.span_mono hsub_S)
          _ ≤ Sset.card := by
                have htf : (Sset : Set ((Fin n ⊕ Fin n) → ZMod 2)).toFinset = Sset := by
                  ext a; simp
                have h := finrank_span_le_card (R := ZMod 2)
                  (Sset : Set ((Fin n ⊕ Fin n) → ZMod 2))
                rwa [htf] at h
          _ ≤ (Finset.univ.image fun j : Fin n => maskByFixing ρ (Pi.single (Sum.inl j) 1)).card +
            1 :=
                Finset.card_insert_le _ _
          _ ≤ n + 1 := by
                have hle := Finset.card_image_le
                  (s := (Finset.univ : Finset (Fin n)))
                  (f := fun j : Fin n => maskByFixing ρ (Pi.single (Sum.inl j) 1))
                simpa using Nat.add_le_add_right hle 1
      exact_mod_cast hcard_le
    · simp only [hnone, ↓reduceIte]
      set i_star := fpeIndex n hn0 (xy ∘ Sum.inl)
      set Pref : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
        (j : ℕ) < (i_star : ℕ) ∧ ρ (Sum.inl j) = .star
      let Sset : Finset ((Fin n ⊕ Fin n) → ZMod 2) :=
        insert (maskByFixing ρ (Pi.single (Sum.inr i_star) 1))
          (insert (maskByFixing ρ (Pi.single (Sum.inl i_star) 1))
            (Pref.image fun j => maskByFixing ρ (Pi.single (Sum.inl j) 1)))
      have hsub_S : maskByFixing ρ '' pathQuerySet T xy ⊆
          insert (0 : (Fin n ⊕ Fin n) → ZMod 2) (Sset : Set _) := by
        rintro _ ⟨v, hv, rfl⟩
        rcases hsub hv with ⟨j, hj, rfl⟩ | hv'
        · rcases hj with ⟨_, hjle⟩ | ⟨habs, _⟩
          · by_cases hjeq : j = i_star
            · subst hjeq
              right
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · have hjlt : (j : ℕ) < (i_star : ℕ) := lt_of_le_of_ne hjle (fun h => hjeq (Fin.ext h))
              cases hρj : ρ (Sum.inl j)
              · left
                ext p
                cases p with
                | inl a =>
                  by_cases haj : a = j
                  · subst haj; simp [maskByFixing_apply, hρj]
                  · simp [maskByFixing_apply, Pi.single_eq_of_ne (show Sum.inl a ≠
                    Sum.inl j by simp [haj])]
                | inr a => simp [maskByFixing_apply]
              · right
                refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
                exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hρj⟩,
                  rfl⟩
          · exact (hnone habs).elim
        · rw [Set.mem_singleton_iff.mp hv']
          right; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      have hspan_zero : Submodule.span (ZMod 2) (insert (0 : (Fin n ⊕ Fin n) →
        ZMod 2) (Sset : Set _)) =
          Submodule.span (ZMod 2) (Sset : Set _) := by
        rw [Submodule.span_insert_zero]
      have hcard_le : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T xy)) ≤ Pref.card + 2 := by
        calc
          Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T xy))
            ≤ Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) (Sset : Set ((Fin n ⊕ Fin n) → ZMod 2))) := by
                rw [← hspan_zero]; exact Submodule.finrank_mono (Submodule.span_mono hsub_S)
          _ ≤ Sset.card := by
                have htf : (Sset : Set ((Fin n ⊕ Fin n) → ZMod 2)).toFinset = Sset := by
                  ext a; simp
                have h := finrank_span_le_card (R := ZMod 2)
                  (Sset : Set ((Fin n ⊕ Fin n) → ZMod 2))
                rwa [htf] at h
          _ ≤ (insert (maskByFixing ρ (Pi.single (Sum.inl i_star) 1))
                (Pref.image fun j => maskByFixing ρ (Pi.single (Sum.inl j) 1))).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ ((Pref.image fun j => maskByFixing ρ (Pi.single (Sum.inl j) 1)).card + 1) + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ Pref.card + 2 := by
                have := Finset.card_image_le (s := Pref)
                  (f := fun j => maskByFixing ρ (Pi.single (Sum.inl j) 1))
                omega
      have hPref_eq : (Pref.card : ℝ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i_star : ℕ)),
            if ρ (Sum.inl j) = .star then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext j; simp [Pref]
      rw [← hPref_eq]
      exact_mod_cast hcard_le
  -- Now evaluate the exact expectation of the RHS under `(ρ, xy)`!
  set p : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hp_pos : 0 < p := by positivity
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn4
  have hp_le_half : p ≤ 1 / 2 := by
    rw [show p = (Real.sqrt (n : ℝ))⁻¹ from rfl, one_div]
    exact inv_anti₀ (by norm_num) hsqrt_ge2
  have hδ_inl : ∀ j : Fin n, coordDelta μ (Sum.inl j) = 2 * p := fun j => by
    rw [coordDelta_eq_of_isZeroBiased hzb (Sum.inl j)]
    have h1 : ((μ.map fun x => x (Sum.inl j)) 1).toReal = p := by
      simp only [μ, fpeDist, map_eval_pi]
      exact bernoulliZMod2_one_toReal ⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ _
    rw [h1]
  have hsum_step :
      skewAvgCostZB T μ ≤
        ∑ ρ : PartialFixing (Fin n ⊕ Fin n), (randPartialFixing μ ρ).toReal *
          ∑ xy : (Fin n ⊕ Fin n) → ZMod 2, (uniformSubcubeDist ρ xy).toReal *
            (if firstOne n (xy ∘ Sum.inl) = none then (n : ℝ) + 1
              else
                (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
                    (j : ℕ) < (fpeIndex n hn0 (xy ∘ Sum.inl) : ℕ)),
                  if ρ (Sum.inl j) = .star then (1 : ℝ) else 0) + 2) := by
    have heq_sq : skewAvgCostZB T μ =
        ∑ ρ : PartialFixing (Fin n ⊕ Fin n), (randPartialFixing μ ρ).toReal *
          (pruneWithFixing ρ T).avgQueries (uniformSubcubeDist ρ) := by
      rw [skewAvgCostZB_eq]
    rw [heq_sq]
    refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [ParityTree.avgQueries_eq_sum]
    refine Finset.sum_le_sum fun xy _ => ?_
    by_cases hxy : xy ∈ fixSubcube ρ
    · exact mul_le_mul_of_nonneg_left (hpoint ρ xy hxy) ENNReal.toReal_nonneg
    · rw [uniformSubcubeDist_eq_zero_of_not_mem hxy]; simp
  -- Split the expectation into: `2` + `(n + 1) * Pr[x = 0]` + `∑_{j < i} Pr[x_0=..=x_{i-1}=0 ∧
  -- x_i=1 ∧ ρ_j=★]`
  have hjoint_eq :
      ∀ (ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2),
        (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal =
          ∏ q : Fin n ⊕ Fin n,
            if ρ q = .zero then (if xy q = 0 then 1 - coordDelta μ q else 0)
            else coordDelta μ q / 2 := by
    intro ρ xy
    rw [randPartialFixing_apply_toReal]
    by_cases hxy : xy ∈ fixSubcube ρ
    · rw [uniformSubcubeDist_of_mem hxy, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, ← inv_pow]
      have hcard_prod : ((2 : ℝ)⁻¹ ^ (Finset.univ.filter fun q => ρ q = .star).card) =
          ∏ q : Fin n ⊕ Fin n, if ρ q = .star then (2 : ℝ)⁻¹ else 1 := by
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [hcard_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      cases hρq : ρ q
      · have hxy0 : xy q = 0 := hxy q hρq
        simp [hxy0]
      · simp [div_eq_mul_inv]
    · rw [uniformSubcubeDist_eq_zero_of_not_mem hxy, ENNReal.toReal_zero, mul_zero]
      symm
      rw [mem_fixSubcube] at hxy
      push Not at hxy
      obtain ⟨q, hρq, hxyq⟩ := hxy
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hρq, hxyq])
  -- Helper: marginal of `(ρ, xy)` on the `Sum.inl` block!
  -- Actually, compute each term directly by `Fintype.prod_sum` over `(ρ, xy) : (Fin n ⊕ Fin n) →
  -- FixingVal × ZMod 2`!
  let w : (Fin n ⊕ Fin n) → (FixingVal × ZMod 2) → ℝ := fun q a =>
    if a.1 = .zero then (if a.2 = 0 then 1 - coordDelta μ q else 0)
    else coordDelta μ q / 2
  have hw_sum : ∀ q : Fin n ⊕ Fin n, ∑ a : FixingVal × ZMod 2, w q a = 1 := fun q => by
    rw [Fintype.sum_prod_type]
    have hfix : (Finset.univ : Finset FixingVal) = {.zero, .star} := by
      ext v; cases v <;> simp
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfix, Finset.sum_pair (by decide : FixingVal.zero ≠ .star),
      hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [w, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide,
      show FixingVal.star ≠ .zero by decide]
    ring
  have hw_x0 : ∀ j : Fin n, ∑ a : FixingVal × ZMod 2, (if a.2 = 0 then w (Sum.inl j) a else 0) =
      1 - p := fun j => by
    rw [Fintype.sum_prod_type]
    have hfix : (Finset.univ : Finset FixingVal) = {.zero, .star} := by ext v; cases v <;> simp
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfix, Finset.sum_pair (by decide : FixingVal.zero ≠ .star),
      hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [w, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide,
      show FixingVal.star ≠ .zero by decide, hδ_inl j]
    ring
  have hw_x1 : ∀ j : Fin n, ∑ a : FixingVal × ZMod 2, (if a.2 = 1 then w (Sum.inl j) a else 0) =
      p := fun j => by
    rw [Fintype.sum_prod_type]
    have hfix : (Finset.univ : Finset FixingVal) = {.zero, .star} := by ext v; cases v <;> simp
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfix, Finset.sum_pair (by decide : FixingVal.zero ≠ .star),
      hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [w, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      show FixingVal.star ≠ .zero by decide, hδ_inl j]
    ring
  have hw_x0_star : ∀ j : Fin n,
      ∑ a : FixingVal × ZMod 2, (if a.2 = 0 ∧ a.1 = .star then w (Sum.inl j) a else 0) = p :=
        fun j => by
    rw [Fintype.sum_prod_type]
    have hfix : (Finset.univ : Finset FixingVal) = {.zero, .star} := by ext v; cases v <;> simp
    have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfix, Finset.sum_pair (by decide : FixingVal.zero ≠ .star),
      hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [w, show (1 : ZMod 2) ≠ 0 by decide, show FixingVal.star ≠ .zero by decide,
      show FixingVal.zero ≠ .star by decide, hδ_inl j, and_true, and_false, ↓reduceIte]
    ring
  -- Helper: evaluate expectation of any product indicator `∏ q, g q (ρ q, xy q)`
  have hexpect_prod : ∀ g : (Fin n ⊕ Fin n) → (FixingVal × ZMod 2) → ℝ,
      (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
          (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
            ∏ q : Fin n ⊕ Fin n, g q (ρ q, xy q)) =
        ∏ q : Fin n ⊕ Fin n, ∑ a : FixingVal × ZMod 2, w q a * g q a := by
    intro g
    let e : (PartialFixing (Fin n ⊕ Fin n) × ((Fin n ⊕ Fin n) → ZMod 2)) ≃
        ((Fin n ⊕ Fin n) → FixingVal × ZMod 2) :=
      { toFun := fun p q => (p.1 q, p.2 q)
        invFun := fun f => (fun q => (f q).1, fun q => (f q).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      ∑ ρ, ∑ xy, (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
          ∏ q, g q (ρ q, xy q)
        = ∑ p : PartialFixing (Fin n ⊕ Fin n) × ((Fin n ⊕ Fin n) → ZMod 2),
            ∏ q, w q (p.1 q, p.2 q) * g q (p.1 q, p.2 q) := by
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_congr rfl fun ⟨ρ, xy⟩ _ => ?_
            rw [hjoint_eq ρ xy, ← Finset.prod_mul_distrib]
      _ = ∑ f : (Fin n ⊕ Fin n) → FixingVal × ZMod 2, ∏ q, w q (f q) * g q (f q) :=
            Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∏ q, ∑ a, w q a * g q a := (Fintype.prod_sum (fun q a => w q a * g q a)).symm
  -- Compute the 3 pieces of the upper bound!
  -- Piece A: `Pr[x = 0] = (1 - p)^n`
  have hprob_zero :
      (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
          (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
            (if firstOne n (xy ∘ Sum.inl) = none then (1 : ℝ) else 0)) = (1 - p) ^ n := by
    have hprod_ind : ∀ (ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2),
        (if firstOne n (xy ∘ Sum.inl) = none then (1 : ℝ) else 0) =
          ∏ q : Fin n ⊕ Fin n, match q with
            | Sum.inl _ => if (ρ q, xy q).2 = 0 then (1 : ℝ) else 0
            | Sum.inr _ => 1 := by
      intro ρ xy
      rw [Fintype.prod_sum_type, Finset.prod_const_one, mul_one]
      by_cases h : firstOne n (xy ∘ Sum.inl) = none
      · simp only [h, ↓reduceIte]
        symm
        exact Finset.prod_eq_one fun i _ => by
          have hi0 : xy (Sum.inl i) = 0 := firstOne_eq_none_iff.mp h i
          simp [hi0]
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin n, xy (Sum.inl i) ≠ 0 := by
          by_contra! hall; exact h (firstOne_eq_none_iff.mpr hall)
        obtain ⟨i, hi⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hstep := hexpect_prod (fun q a => match q with
      | Sum.inl _ => if a.2 = 0 then (1 : ℝ) else 0
      | Sum.inr _ => 1)
    have hlhs :
        (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
            (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
              (if firstOne n (xy ∘ Sum.inl) = none then (1 : ℝ) else 0)) =
          ∏ q : Fin n ⊕ Fin n, ∑ a : FixingVal × ZMod 2,
            w q a * (match q with | Sum.inl _ => if a.2 =
              0 then (1 : ℝ) else 0 | Sum.inr _ => 1) := by
      rw [← hstep]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun xy _ => ?_
      rw [hprod_ind ρ xy]
    rw [hlhs, Fintype.prod_sum_type]
    have h1 : ∏ i : Fin n, ∑ a : FixingVal × ZMod 2,
        w (Sum.inl i) a * (if a.2 = 0 then (1 : ℝ) else 0) = (1 - p) ^ n := by
      calc
        ∏ i : Fin n, ∑ a, w (Sum.inl i) a * (if a.2 = 0 then (1 : ℝ) else 0)
          = ∏ i : Fin n, (1 - p) := Finset.prod_congr rfl fun i _ => by
              rw [← hw_x0 i]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        _ = (1 - p) ^ n := by simp
    have h2 : ∏ j : Fin n, ∑ a : FixingVal × ZMod 2, w (Sum.inr j) a * 1 = 1 :=
      Finset.prod_eq_one fun j _ => by simpa [mul_one] using hw_sum (Sum.inr j)
    rw [h1, h2, mul_one]
  -- Piece B: For `j < i`, `Pr[firstOne = some i ∧ ρ_j = ★] = (1 - p)^{i - 1} * p^2`
  have hprob_pair : ∀ (i j : Fin n), (j : ℕ) < (i : ℕ) →
      (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
          (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
            (if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0)) =
        (1 - p) ^ ((i : ℕ) - 1) * p ^ 2 := by
    intro i j hji
    have hprod_ind : ∀ (ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2),
        (if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0) =
          ∏ q : Fin n ⊕ Fin n, match q with
            | Sum.inl k =>
              if k = j then (if (ρ q, xy q).2 = 0 ∧ (ρ q, xy q).1 = .star then (1 : ℝ) else 0)
              else if (k : ℕ) < (i : ℕ) then (if (ρ q, xy q).2 = 0 then (1 : ℝ) else 0)
              else if k = i then (if (ρ q, xy q).2 = 1 then (1 : ℝ) else 0)
              else 1
            | Sum.inr _ => 1 := by
      intro ρ xy
      rw [Fintype.prod_sum_type, Finset.prod_const_one, mul_one]
      by_cases h : firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star
      · simp only [h]
        obtain ⟨h1i, hprev⟩ := firstOne_eq_some_iff.mp h.1
        symm
        refine Finset.prod_eq_one fun k _ => ?_
        by_cases hkj : k = j
        · have hj0 : xy (Sum.inl j) = 0 := hprev j hji
          subst hkj; simp [hj0, h.2]
        · by_cases hklt : (k : ℕ) < (i : ℕ)
          · have hk0 : xy (Sum.inl k) = 0 := hprev k hklt
            simp [hkj, hklt, hk0]
          · by_cases hki : k = i
            · have hi1 : xy (Sum.inl i) = 1 := h1i
              subst hki; simp [hkj, hi1]
            · simp [hkj, hklt, hki]
      · simp only [h, ite_false]
        symm
        by_cases hρj : ρ (Sum.inl j) = .star
        · have hnot : firstOne n (xy ∘ Sum.inl) ≠ some i := fun hf => h ⟨hf, hρj⟩
          rw [ne_eq, firstOne_eq_some_iff] at hnot
          push Not at hnot
          by_cases hxi : xy (Sum.inl i) = 1
          · obtain ⟨k, hki, hxk⟩ := hnot hxi
            have hxk' : xy (Sum.inl k) ≠ 0 := hxk
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            by_cases hkj : k = j
            · subst hkj; simp [hxk']
            · simp [hkj, show (k : ℕ) < (i : ℕ) from hki, hxk']
          · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            have hij : i ≠ j := fun heq => by omega
            simp [hij, hxi]
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [hρj]
    have hstep := hexpect_prod (fun q a => match q with
      | Sum.inl k =>
        if k = j then (if a.2 = 0 ∧ a.1 = .star then (1 : ℝ) else 0)
        else if (k : ℕ) < (i : ℕ) then (if a.2 = 0 then (1 : ℝ) else 0)
        else if k = i then (if a.2 = 1 then (1 : ℝ) else 0)
        else 1
      | Sum.inr _ => 1)
    have hlhs :
        (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
            (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
              (if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0)) =
          ∏ q : Fin n ⊕ Fin n, ∑ a : FixingVal × ZMod 2,
            w q a * (match q with
              | Sum.inl k =>
                if k = j then (if a.2 = 0 ∧ a.1 = .star then (1 : ℝ) else 0)
                else if (k : ℕ) < (i : ℕ) then (if a.2 = 0 then (1 : ℝ) else 0)
                else if k = i then (if a.2 = 1 then (1 : ℝ) else 0)
                else 1
              | Sum.inr _ => 1) := by
      rw [← hstep]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun xy _ => ?_
      rw [hprod_ind ρ xy]
    rw [hlhs, Fintype.prod_sum_type]
    have h2 : ∏ m : Fin n, ∑ a : FixingVal × ZMod 2, w (Sum.inr m) a * 1 = 1 :=
      Finset.prod_eq_one fun m _ => by simpa [mul_one] using hw_sum (Sum.inr m)
    rw [h2, mul_one]
    have heval_k : ∀ k : Fin n,
        (∑ a : FixingVal × ZMod 2, w (Sum.inl k) a *
          (if k = j then (if a.2 = 0 ∧ a.1 = .star then (1 : ℝ) else 0)
            else if (k : ℕ) < (i : ℕ) then (if a.2 = 0 then (1 : ℝ) else 0)
            else if k = i then (if a.2 = 1 then (1 : ℝ) else 0)
            else 1)) =
          if k = j then p
          else if (k : ℕ) < (i : ℕ) then 1 - p
          else if k = i then p
          else 1 := fun k => by
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte, ← hw_x0_star j]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      · by_cases hklt : (k : ℕ) < (i : ℕ)
        · simp only [hkj, hklt, ↓reduceIte, ← hw_x0 k]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        · by_cases hki : k = i
          · simp only [hkj, hklt, ↓reduceIte]
            simp only [hki, ↓reduceIte, ← hw_x1 i]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          · simp only [hkj, hklt, hki, ↓reduceIte, mul_one, hw_sum]
    simp_rw [heval_k]
    -- Evaluate the product over `k : Fin n`
    have hij : i ≠ j := fun h => by omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    have hj_term : (if j = j then p else if (j : ℕ) < (i : ℕ) then 1 - p else if j =
      i then p else 1) = p := by
      simp
    have hi_term : (if i = j then p else if (i : ℕ) < (i : ℕ) then 1 - p else if i =
      i then p else 1) = p := by
      simp [hij]
    set Slt : Finset (Fin n) := (Finset.univ.filter fun k : Fin n => (k : ℕ) < (i : ℕ)).erase j
    have hrest :
        ∏ k ∈ (Finset.univ.erase j).erase i,
          (if k = j then p else if (k : ℕ) < (i : ℕ) then 1 - p else if k = i then p else 1) =
          (1 - p) ^ Slt.card := by
      rw [← Finset.prod_subset (s₁ := Slt) (by
        intro k hk
        have hkj := (Finset.mem_erase.mp hk).1
        have hklt := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        have hki : k ≠ i := fun h => by omega
        exact Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩)]
      · calc
          ∏ k ∈ Slt, (if k = j then p else if (k : ℕ) < (i : ℕ) then 1 - p else if k =
            i then p else 1)
            = ∏ _k ∈ Slt, (1 - p) := Finset.prod_congr rfl fun k hk => by
                have hkj := (Finset.mem_erase.mp hk).1
                have hklt := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
                simp [hkj, hklt]
          _ = (1 - p) ^ Slt.card := Finset.prod_const _
      · intro k hk hkS
        have hki := (Finset.mem_erase.mp hk).1
        have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hklt : ¬(k : ℕ) < (i : ℕ) := fun hlt =>
          hkS (Finset.mem_erase.mpr ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
        simp [hkj, hklt, hki]
    have hSlt_card : Slt.card = (i : ℕ) - 1 := by
      have hj_in : j ∈ Finset.univ.filter fun k : Fin n => (k : ℕ) < (i : ℕ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      rw [Finset.card_erase_of_mem hj_in]
      have hcard_lt : (Finset.univ.filter fun k : Fin n => (k : ℕ) < (i : ℕ)).card = (i : ℕ) := by
        have hbij : (Finset.univ.filter fun k : Fin n => (k : ℕ) < (i : ℕ)).card =
            (Finset.range (i : ℕ)).card := by
          refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
          · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro m hm
            have hmi := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hmi i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcard_lt]
    rw [hj_term, hi_term, hrest, hSlt_card]
    ring
  -- Combine the 3 expectations cleanly!
  have htotal :
      (∑ ρ : PartialFixing (Fin n ⊕ Fin n), (randPartialFixing μ ρ).toReal *
          ∑ xy : (Fin n ⊕ Fin n) → ZMod 2, (uniformSubcubeDist ρ xy).toReal *
            (if firstOne n (xy ∘ Sum.inl) = none then (n : ℝ) + 1
              else
                (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
                    (j : ℕ) < (fpeIndex n hn0 (xy ∘ Sum.inl) : ℕ)),
                  if ρ (Sum.inl j) = .star then (1 : ℝ) else 0) + 2)) ≤
        ((n : ℝ) + 1) * (1 - p) ^ n +
          (∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) * p ^ 2) + 2 := by
    have hsplit :
        ∀ (ρ : PartialFixing (Fin n ⊕ Fin n)) (xy : (Fin n ⊕ Fin n) → ZMod 2),
          (if firstOne n (xy ∘ Sum.inl) = none then (n : ℝ) + 1
            else
              (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
                  (j : ℕ) < (fpeIndex n hn0 (xy ∘ Sum.inl) : ℕ)),
                if ρ (Sum.inl j) = .star then (1 : ℝ) else 0) + 2) ≤
            ((n : ℝ) + 1) * (if firstOne n (xy ∘ Sum.inl) = none then (1 : ℝ) else 0) +
              (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0) +
              2 := by
      intro ρ xy
      cases hfo : firstOne n (xy ∘ Sum.inl) with
      | none =>
        simp only [↓reduceIte, mul_one, reduceCtorEq, false_and, Finset.sum_const_zero, add_zero]
        linarith
      | some i_star =>
        have hidx : fpeIndex n hn0 (xy ∘ Sum.inl) = i_star := by simp [fpeIndex, hfo]
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_add, hidx]
        have hsum_i :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                if some i_star = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i_star : ℕ)),
                if ρ (Sum.inl j) = .star then (1 : ℝ) else 0 := by
          rw [Finset.sum_eq_single i_star]
          · refine Finset.sum_congr rfl fun j _ => by simp
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Ne.symm hne]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        rw [hsum_i]
    have hnorm :
        (∑ ρ : PartialFixing (Fin n ⊕ Fin n), ∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
            (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal) = 1 := by
      have h1 := hexpect_prod (fun _ _ => (1 : ℝ))
      simpa [mul_one, hw_sum] using h1
    calc
      ∑ ρ, (randPartialFixing μ ρ).toReal * ∑ xy, (uniformSubcubeDist ρ xy).toReal * _
        = ∑ ρ, ∑ xy, (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal * _ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ => by ring
      _ ≤ ∑ ρ, ∑ xy, (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
            (((n : ℝ) + 1) * (if firstOne n (xy ∘ Sum.inl) = none then (1 : ℝ) else 0) +
              (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star then (1 : ℝ) else 0) +
              2) :=
            Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun xy _ =>
              mul_le_mul_of_nonneg_left (hsplit ρ xy) (by positivity)
      _ = ((n : ℝ) + 1) * (1 - p) ^ n +
            (∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) * p ^ 2) + 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · rw [← hprob_zero, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ρ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun xy _ => by ring
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                calc
                  ∑ xy, ∑ ρ, ∑ i : Fin n,
                      ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                        (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal *
                          (if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star
                            then (1 : ℝ) else 0)
                    = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                        ∑ ρ, ∑ xy, (randPartialFixing μ ρ).toReal *
                          (uniformSubcubeDist ρ xy).toReal *
                          (if firstOne n (xy ∘ Sum.inl) = some i ∧ ρ (Sum.inl j) = .star
                            then (1 : ℝ) else 0) := by
                        rw [Finset.sum_comm]
                        calc
                          ∑ ρ, ∑ xy, ∑ i : Fin n, _
                            = ∑ ρ, ∑ i : Fin n, ∑ xy, _ :=
                                Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
                          _ = ∑ i : Fin n, ∑ ρ, ∑ xy, _ := Finset.sum_comm
                          _ = ∑ i : Fin n, ∑ j ∈ _, ∑ ρ, ∑ xy, _ := by
                                refine Finset.sum_congr rfl fun i _ => ?_
                                calc
                                  ∑ ρ, ∑ xy, ∑ j ∈ _, _
                                    = ∑ ρ, ∑ j ∈ _, ∑ xy, _ :=
                                        Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
                                  _ = ∑ j ∈ _, ∑ ρ, ∑ xy, _ := Finset.sum_comm
                  _ = ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)),
                        (1 - p) ^ ((i : ℕ) - 1) * p ^ 2 := by
                        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
                        exact hprob_pair i j (Finset.mem_filter.mp hj).2
                  _ = ∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) * p ^ 2 := by
                        refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.sum_const, nsmul_eq_mul]
                        have hcard_lt :
                            (Finset.univ.filter fun j : Fin n => (j : ℕ) < (i : ℕ)).card =
                            (i : ℕ) := by
                          have hbij : (Finset.univ.filter fun j : Fin n => (j : ℕ) < (i : ℕ)).card =
                              (Finset.range (i : ℕ)).card := by
                            refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
                            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                            · intro k₁ _ k₂ _ h; exact Fin.ext h
                            · intro m hm
                              exact ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩,
                                  rfl⟩
                          rw [hbij, Finset.card_range]
                        rw [hcard_lt]; ring
            · have : (∑ ρ, ∑ xy,
                (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal * 2) =
                  (∑ ρ, ∑ xy,
                    (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ xy).toReal) * 2 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
              rw [this, hnorm, one_mul]
  -- Bound the two elementary numeric sums:
  -- (1) `((n : ℝ) + 1) * (1 - p)^n ≤ 1` (since `1 - p ≤ exp(-p)` and `(n + 1) ≤ exp(√n)` for `n ≥
  -- 4`,
  --     using `exp(x) ≥ 1 + x + x^2 / 2 + x^3 / 6`? Even easier: `(1 + x)^2` or `exp(√n) ≥ (√n)^2 /
  -- 2 + (√n)^4 / 24`!)
  -- Actually `((n : ℝ) + 1) * (1 - p)^n ≤ 2` is super easy: `(1 - p)^n ≤ exp(-n p) = exp(-√n)`, and
  -- for `x = √n ≥ 2`: `exp(x) = exp(x/2)^2` and `exp(y) ≥ 1 + y + y^2/2`
  -- (`Real.sum_le_exp_of_nonneg`) ->
  -- `exp(x) ≥ (1 + x/2 + x^2/8)^2 ≥ 1 + x^2/4 + x^2/4 = 1 + x^2/2`? Wait: `(1 + x/2 + x^2/8)^2 ≥ (1
  -- + x^2/2)`!
  -- So `(n + 1) / exp(√n) ≤ (x^2 + 1) / (x^2/2 + 1) ≤ 2`!
  -- Wait: AND the second sum is `≤ 1`!!
  -- Check: `∑_{k=1}^{n-1} k (1 - p)^{k - 1} p^2 ≤ ∑_{k=1}^∞ k (1 - p)^{k - 1} p^2 = 1`!
  -- Prove finite telescoping: `p^2 * ∑_{k=0}^{n-1} k (1 - p)^{k - 1} ≤ 1`!
  -- Check finite identity: for `r = 1 - p`: `(1 - r)^2 * ∑_{k=1}^m k r^{k - 1} = 1 - (m + 1) r^m +
  -- m r^{m + 1} ≤ 1`!!
  -- OH!! `1 - (m + 1) r^m + m r^{m + 1} = 1 - r^m (1 + m (1 - r)) ≤ 1`! THREE LINES OF INDUCTION!!
  have hgeom : ∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) * p ^ 2 ≤ 1 := by
    have htele : ∀ m : ℕ,
        p ^ 2 * ∑ k ∈ Finset.range m, (k : ℝ) * (1 - p) ^ (k - 1) ≤ 1 := by
      intro m
      have hexact : ∀ m : ℕ,
          p ^ 2 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (1 - p) ^ (k - 1) =
            1 - (1 - p) ^ m * (1 + (m : ℝ) * p) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ihm]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
          ring
      cases m with
      | zero => simp
      | succ m =>
        rw [hexact m]
        have h1p : 0 ≤ 1 - p := by linarith
        have hnn : 0 ≤ (1 - p) ^ m * (1 + (m : ℝ) * p) := by positivity
        linarith
    calc
      ∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) * p ^ 2
        = p ^ 2 * ∑ i : Fin n, (i : ℝ) * (1 - p) ^ ((i : ℕ) - 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = p ^ 2 * ∑ k ∈ Finset.range n, (k : ℝ) * (1 - p) ^ (k - 1) := by
            congr 1
            exact Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * (1 - p) ^ (k - 1)) n
      _ ≤ 1 := htele n
  have hzero_bd : ((n : ℝ) + 1) * (1 - p) ^ n ≤ 2 := by
    have h1p_exp : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p); linarith
    have hpow : (1 - p) ^ n ≤ Real.exp (-(Real.sqrt (n : ℝ))) := by
      have h1 : (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
        pow_le_pow_left₀ (by linarith) h1p_exp n
      have h2 : (Real.exp (-p)) ^ n = Real.exp (-(Real.sqrt (n : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        simp only [p]
        field_simp [hsq_ne]
        linarith
      exact h1.trans_eq h2
    have hexp_ge : ((n : ℝ) + 1) / 2 ≤ Real.exp (Real.sqrt (n : ℝ)) := by
      set x := Real.sqrt (n : ℝ)
      have hx2 : x ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hhalf : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
          pow_one, Nat.cast_one, div_one, zero_add] at this
        norm_num at this
        linarith
      have hsq_exp : Real.exp (x / 2) ^ 2 = Real.exp x := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hlb : (1 + x / 2 + (x / 2) ^ 2 / 2) ^ 2 ≤ Real.exp x := by
        rw [← hsq_exp]
        exact pow_le_pow_left₀ (by positivity) hhalf 2
      have hpoly : (x ^ 2 + 1) / 2 ≤ (1 + x / 2 + (x / 2) ^ 2 / 2) ^ 2 := by
        have hx_nn : 0 ≤ x := by positivity
        nlinarith [sq_nonneg x]
      rw [hx2] at hpoly
      exact hpoly.trans hlb
    have hexp_pos : 0 < Real.exp (Real.sqrt (n : ℝ)) := Real.exp_pos _
    calc
      ((n : ℝ) + 1) * (1 - p) ^ n
        ≤ ((n : ℝ) + 1) * Real.exp (-(Real.sqrt (n : ℝ))) := by gcongr
      _ = ((n : ℝ) + 1) / Real.exp (Real.sqrt (n : ℝ)) := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ 2 := by rw [div_le_iff₀ hexp_pos]; linarith
  linarith

/-! ### Discrepancy Lower & Upper Bounds for `FPE_n` (`claim:disc_lb`) -/

/-- **Claim (`claim:disc_lb`)**: For every `n ≥ 1`,
`disc(FPE_n, μ) ≥ (1 / 2) * log₂ n - 1` (via `‖\widehat{F_μ}‖_∞ ≤ 2 / √n`). -/
theorem fpe_disc_lb (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) - 1 ≤
      discDist (fpeFun n (by omega)) (fpeDist n (by omega)) := by
  classical
  have hn0 : 0 < n := by omega
  set μ := fpeDist n hn0
  set f := fpeFun n hn0
  set F := associatedFunc f μ
  -- Show `|F̂(z)| ≤ 2 / √n` for every `z : Fin n ⊕ Fin n → ZMod 2`!
  have hF_bd : fourierInfNorm F ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [fourierInfNorm_le_iff]
    intro z
    have hF_eval : fourierTransform F z =
        ∑ xy : Fin n ⊕ Fin n → ZMod 2,
          signBool (f xy) * (μ xy).toReal * zmod2Sign (dotProduct xy z) :=
      (fourierTransform_associatedFunc f μ z).trans
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
    rw [hF_eval]
    let α : Fin n → ZMod 2 := z ∘ Sum.inl
    let β : Fin n → ZMod 2 := z ∘ Sum.inr
    -- Factor `(xy)` into `(x, y)` via `Equiv.sumArrowEquivProdArrow`!
    let e : ((Fin n ⊕ Fin n) → ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
      Equiv.sumArrowEquivProdArrow _ _ _
    let μX : PMF (Fin n → ZMod 2) := PMF.pi fun _ : Fin n =>
      bernoulliZMod2 ⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ (by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn1
        exact_mod_cast inv_le_one_of_one_le₀ h1)
    let μY : PMF (Fin n → ZMod 2) := PMF.pi fun _ : Fin n => bernoulliZMod2 (1 / 2) (by norm_num)
    have hμ_fac : ∀ xy : (Fin n ⊕ Fin n) → ZMod 2,
        (μ xy).toReal = (μX (xy ∘ Sum.inl)).toReal * (μY (xy ∘ Sum.inr)).toReal := fun xy => by
      simp only [μ, fpeDist, μX, μY, PMF.pi_apply, Fintype.prod_sum_type, ENNReal.toReal_mul,
        Function.comp_apply]
    have hμY_unif : ∀ y : Fin n → ZMod 2, (μY y).toReal = (2 : ℝ)⁻¹ ^ n := fun y => by
      simp only [μY, PMF.pi_apply, ENNReal.toReal_prod]
      calc
        ∏ j : Fin n, (bernoulliZMod2 (1 / 2) (by norm_num) (y j)).toReal
          = ∏ _j : Fin n, (2 : ℝ)⁻¹ := Finset.prod_congr rfl fun j _ => by
              rcases zmod2_eq_zero_or_one (y j) with hy | hy
              · rw [hy, bernoulliZMod2_zero_toReal]; norm_num
              · rw [hy, bernoulliZMod2_one_toReal]; norm_num
        _ = (2 : ℝ)⁻¹ ^ n := by simp
    have hsum_eq :
        (∑ xy : (Fin n ⊕ Fin n) → ZMod 2,
            signBool (f xy) * (μ xy).toReal * zmod2Sign (dotProduct xy z)) =
          ∑ x : Fin n → ZMod 2, (μX x).toReal * zmod2Sign (dotProduct x α) *
            ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → ZMod 2,
              zmod2Sign (dotProduct y (β + Pi.single (fpeIndex n hn0 x) 1))) := by
      have hbij := Fintype.sum_equiv e
        (fun xy => signBool (f xy) * (μ xy).toReal * zmod2Sign (dotProduct xy z))
        (fun p => (μX p.1).toReal * zmod2Sign (dotProduct p.1 α) *
          ((2 : ℝ)⁻¹ ^ n * zmod2Sign (dotProduct p.2 (β + Pi.single (fpeIndex n hn0 p.1) 1))))
        (fun xy => by
          rw [hμ_fac xy, hμY_unif]
          have hdot : dotProduct xy z =
              dotProduct (xy ∘ Sum.inl) α + dotProduct (xy ∘ Sum.inr) β := by
            simp only [dotProduct, Fintype.sum_sum_type, α, β, Function.comp_apply]
          have hsign_f :
              signBool (f xy) = zmod2Sign (xy (Sum.inr (fpeIndex n hn0 (xy ∘ Sum.inl)))) := by
            simp only [f, fpeFun]
            rcases zmod2_eq_zero_or_one
                (xy (Sum.inr (fpeIndex n hn0 (xy ∘ Sum.inl)))) with h | h <;>
              simp [h]
          rw [hdot, zmod2Sign_add, hsign_f]
          have hdot2 : dotProduct (xy ∘ Sum.inr) (β + Pi.single (fpeIndex n hn0 (xy ∘ Sum.inl)) 1) =
              dotProduct (xy ∘ Sum.inr) β + xy (Sum.inr (fpeIndex n hn0 (xy ∘ Sum.inl))) := by
            rw [dotProduct_add, dotProduct_single, mul_one]; rfl
          change _ = (μX (xy ∘ Sum.inl)).toReal * zmod2Sign (dotProduct (xy ∘ Sum.inl) α) *
            ((2 : ℝ)⁻¹ ^ n * zmod2Sign (dotProduct (xy ∘ Sum.inr)
              (β + Pi.single (fpeIndex n hn0 (xy ∘ Sum.inl)) 1)))
          rw [hdot2, zmod2Sign_add]
          ring)
      rw [hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsum_eq]
    have hinner : ∀ x : Fin n → ZMod 2,
        ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → ZMod 2,
            zmod2Sign (dotProduct y (β + Pi.single (fpeIndex n hn0 x) 1))) =
          if β = Pi.single (fpeIndex n hn0 x) 1 then (1 : ℝ) else 0 := fun x => by
      have hcomm : ∀ y : Fin n → ZMod 2,
          dotProduct y (β + Pi.single (fpeIndex n hn0 x) 1) =
            dotProduct (β + Pi.single (fpeIndex n hn0 x) 1) y := fun y => dotProduct_comm _ _
      simp_rw [hcomm]
      have hs := sum_zmod2Sign_eq (β + Pi.single (fpeIndex n hn0 x) 1)
      have hs' :
          (∑ y : Fin n → ZMod 2, zmod2Sign (dotProduct (β + Pi.single (fpeIndex n hn0 x) 1) y)) =
            if β + Pi.single (fpeIndex n hn0 x) 1 = 0 then
              (2 : ℝ) ^ Fintype.card (Fin n) else 0 :=
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans hs
      rw [hs']
      have hiff : β + Pi.single (fpeIndex n hn0 x) 1 = 0 ↔ β = Pi.single (fpeIndex n hn0 x) 1 := by
        constructor
        · intro h0
          have := congrArg (· + Pi.single (fpeIndex n hn0 x) 1) h0
          simpa [add_assoc, zmod2_add_self] using this
        · intro heq; rw [heq, zmod2_add_self]
      have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      by_cases hb : β = Pi.single (fpeIndex n hn0 x) 1
      · rw [hiff.mpr hb]
        simp only [↓reduceIte, hb, Fintype.card_fin, hpow]
      · simp [mt hiff.mp hb, hb]
    simp_rw [hinner]
    by_cases hβ : ∃ i_star : Fin n, β = Pi.single i_star 1
    · obtain ⟨i_star, hβ_eq⟩ := hβ
      simp_rw [hβ_eq]
      have hle :
          |∑ x : Fin n → ZMod 2, (μX x).toReal * zmod2Sign (dotProduct x α) *
              if (Pi.single i_star (1 : ZMod 2) : Fin n → ZMod 2) =
                  Pi.single (fpeIndex n hn0 x) (1 : ZMod 2) then (1 : ℝ) else 0| ≤
            ∑ x : Fin n → ZMod 2,
              if fpeIndex n hn0 x = i_star then (μX x).toReal else 0 := by
        calc
          |∑ x : Fin n → ZMod 2, _|
            ≤ ∑ x : Fin n → ZMod 2,
                |(μX x).toReal * zmod2Sign (dotProduct x α) *
                  if (Pi.single i_star (1 : ZMod 2) : Fin n → ZMod 2) =
                      Pi.single (fpeIndex n hn0 x) (1 : ZMod 2) then (1 : ℝ) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : Fin n → ZMod 2, if fpeIndex n hn0 x = i_star then (μX x).toReal else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : (Pi.single i_star (1 : ZMod 2) : Fin n → ZMod 2) =
                    Pi.single (fpeIndex n hn0 x) (1 : ZMod 2) ↔
                  fpeIndex n hn0 x = i_star := by
                constructor
                · intro h
                  by_contra hne
                  have := congr_fun h i_star
                  simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
                · intro h; rw [h]
              by_cases h : fpeIndex n hn0 x = i_star
              · simp [hiff.mpr h, h, abs_mul, abs_zmod2Sign, abs_of_nonneg ENNReal.toReal_nonneg]
              · simp [mt hiff.mp h, h]
      refine hle.trans ?_
      -- `fpeIndex x = i_star` implies `x i_star = 1 ∨ x = 0`, so mass `≤ Pr[x_{i*} = 1] + Pr[x =
      -- 0]`.
      have hsplit_x :
          (∑ x : Fin n → ZMod 2, if fpeIndex n hn0 x = i_star then (μX x).toReal else 0) ≤
            (∑ x : Fin n → ZMod 2, if x i_star = 1 then (μX x).toReal else 0) + (μX 0).toReal := by
        have hpt : ∀ x : Fin n → ZMod 2,
            (if fpeIndex n hn0 x = i_star then (μX x).toReal else 0) ≤
              (if x i_star = 1 then (μX x).toReal else 0) +
                (if x = 0 then (μX x).toReal else 0) := by
          intro x
          by_cases h : fpeIndex n hn0 x = i_star
          · simp only [h, ↓reduceIte]
            cases hfo : firstOne n x with
            | none =>
              have hx0 : x = 0 := funext (firstOne_eq_none_iff.mp hfo)
              simp only [hx0, ↓reduceIte]
              have : 0 ≤ if (0 : Fin n → ZMod 2) i_star = 1 then (μX 0).toReal else 0 := by
                split_ifs <;> positivity
              linarith
            | some j =>
              have hji : j = i_star := by simpa [fpeIndex, hfo] using h
              have hx1 : x i_star = 1 := hji ▸ (firstOne_eq_some_iff.mp hfo).1
              simp only [hx1, ↓reduceIte]
              have : 0 ≤ if x = 0 then (μX x).toReal else 0 := by split_ifs <;> positivity
              linarith
          · simp only [h, ↓reduceIte]; split_ifs <;> positivity
        calc
          ∑ x, (if fpeIndex n hn0 x = i_star then (μX x).toReal else 0)
            ≤ ∑ x, ((if x i_star = 1 then (μX x).toReal else 0) +
                (if x = 0 then (μX x).toReal else 0)) := Finset.sum_le_sum fun x _ => hpt x
          _ = (∑ x, if x i_star = 1 then (μX x).toReal else 0) + (μX 0).toReal := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ 0]
                simp
      refine hsplit_x.trans ?_
      have hmarg : (∑ x : Fin n → ZMod 2, if x i_star = 1 then (μX x).toReal else 0) =
          (Real.sqrt (n : ℝ))⁻¹ := by
        have hm := map_eval_pi
          (fun _ : Fin n => bernoulliZMod2 ⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ (by
            have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              calc (1 : ℝ) = Real.sqrt 1 := by simp
              _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn1
            exact_mod_cast inv_le_one_of_one_le₀ h1)) i_star
        have happly : (μX.map (fun x => x i_star) 1).toReal = (Real.sqrt (n : ℝ))⁻¹ := by
          rw [show μX.map (fun x => x i_star) = _ from hm]
          exact bernoulliZMod2_one_toReal (⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ : ℝ≥0) _
        rw [← happly, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases h : x i_star = 1
          · simp [h]
          · simp [h, Ne.symm h]
      have hzero : (μX 0).toReal ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        have hval : (μX 0).toReal = (1 - (Real.sqrt (n : ℝ))⁻¹) ^ n := by
          simp only [μX, PMF.pi_apply, ENNReal.toReal_prod]
          calc
            ∏ j : Fin n, (bernoulliZMod2 _ _ 0).toReal
              = ∏ _j : Fin n, (1 - (Real.sqrt (n : ℝ))⁻¹) := Finset.prod_congr rfl fun _ _ =>
                  bernoulliZMod2_zero_toReal (⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩ : ℝ≥0) _
            _ = (1 - (Real.sqrt (n : ℝ))⁻¹) ^ n := by simp
        rw [hval]
        have h1 : 1 - (Real.sqrt (n : ℝ))⁻¹ ≤ Real.exp (-(Real.sqrt (n : ℝ))⁻¹) := by
          have := Real.add_one_le_exp (-(Real.sqrt (n : ℝ))⁻¹); linarith
        have hnn : 0 ≤ 1 - (Real.sqrt (n : ℝ))⁻¹ := by
          have h1' : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn1
          linarith [inv_le_one_of_one_le₀ h1']
        have h2 : (1 - (Real.sqrt (n : ℝ))⁻¹) ^ n ≤ Real.exp (-(Real.sqrt (n : ℝ))) := by
          calc
            (1 - (Real.sqrt (n : ℝ))⁻¹) ^ n ≤ (Real.exp (-(Real.sqrt (n : ℝ))⁻¹)) ^ n :=
              pow_le_pow_left₀ hnn h1 n
            _ = Real.exp (-(Real.sqrt (n : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1
              have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt (by positivity)
              have hne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
              field_simp [hne]; linarith
        have h3 : Real.exp (-(Real.sqrt (n : ℝ))) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.sqrt (n : ℝ))])
        exact h2.trans h3
      linarith
    · have hzero : ∀ x : Fin n → ZMod 2,
          (if β = Pi.single (fpeIndex n hn0 x) 1 then (1 : ℝ) else 0) = 0 := fun x => by
        have hne : β ≠ Pi.single (fpeIndex n hn0 x) 1 := fun h => hβ ⟨fpeIndex n hn0 x, h⟩
        simp [hne]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero, abs_zero]
      positivity
  -- Conclude via `disc_characterisation` (`maxBias f μ ≤ fourierInfNorm F ≤ 2 / √n`)!
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn0⟩⟩
  have hchar := disc_characterisation f μ
  have hmb_le : maxBias f μ ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := hchar.2.1.trans hF_bd
  rw [discDist_eq]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (maxBias_pos f μ) hmb_le
  have hrhs : Real.logb 2 (2 * (Real.sqrt (n : ℝ))⁻¹) = 1 - (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
      Real.logb_inv, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    ring
  linarith

/-! ### Upper Bound on `D^×(FPE_n)` and `R_{1/3}(FPE_n)` via `amplification_trick` -/

/-- Lift a deterministic parity tree for `FFO_n` to `Fin n ⊕ Fin n` by appending a single `y_i`
query at each leaf. -/
private def liftFpeTree (n : ℕ) (hn0 : 0 < n) :
    ParityTree (Fin n) (Option (Fin n)) → ParityTree (Fin n ⊕ Fin n) Bool
  | .leaf opt =>
    let i := opt.getD ⟨0, hn0⟩
    .node (Pi.single (Sum.inr i) 1) (.leaf false) (.leaf true)
  | .node a t₀ t₁ =>
    .node (fun p => match p with | Sum.inl j => a j | Sum.inr _ => 0)
      (liftFpeTree n hn0 t₀) (liftFpeTree n hn0 t₁)

private theorem liftFpeTree_eval (n : ℕ) (hn0 : 0 < n)
    (T : ParityTree (Fin n) (Option (Fin n))) (xy : (Fin n ⊕ Fin n) → ZMod 2) :
    (liftFpeTree n hn0 T).eval xy =
      decide (xy (Sum.inr ((T.eval (xy ∘ Sum.inl)).getD ⟨0, hn0⟩)) = 1) := by
  induction T with
  | leaf opt =>
    simp only [liftFpeTree, ParityTree.eval_node, single_dotProduct, one_mul, ParityTree.eval_leaf]
    rcases zmod2_eq_zero_or_one (xy (Sum.inr (opt.getD ⟨0, hn0⟩))) with h | h <;> simp [h]
  | node a t₀ t₁ ih₀ ih₁ =>
    have hdot : dotProduct (fun p : Fin n ⊕ Fin n => match p with
        | Sum.inl j => a j | Sum.inr _ => 0) xy = dotProduct a (xy ∘ Sum.inl) := by
      simp [dotProduct, Fintype.sum_sum_type]
    simp only [liftFpeTree, ParityTree.eval_node, hdot]
    by_cases h : dotProduct a (xy ∘ Sum.inl) = 0
    · simp only [h, ↓reduceIte]; exact ih₀
    · simp only [h, ↓reduceIte]; exact ih₁

private theorem liftFpeTree_depth_le (n : ℕ) (hn0 : 0 < n)
    (T : ParityTree (Fin n) (Option (Fin n))) :
    (liftFpeTree n hn0 T).depth ≤ T.depth + 1 := by
  induction T with
  | leaf opt => simp [liftFpeTree, ParityTree.depth_node, ParityTree.depth_leaf]
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [liftFpeTree, ParityTree.depth_node]
    omega

/-- Upper bound `R_{1/3}(FPE_n) ≤ 24 * (log₂(n + 2) + log₂ 3 + 3) + 1`, hence
`D^×(FPE_n) ≤ O(log n)`. -/
theorem fpe_randComplexity_le (n : ℕ) (hn : 1 ≤ n) :
    (randComplexity (1 / 3) (fpeFun n (by omega)) : ℝ) ≤
      24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 3 + 3) + 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨cT, hcT_comp, hcT_dep⟩ := exists_computes_depth_eq_randComplexity
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (firstOne n)
  let cF : RandParityTree (Fin n ⊕ Fin n) Bool := cT.mapTree (liftFpeTree n hn0)
  have hcomp : cF.Computes (1 / 3) (fpeFun n hn0) := by
    rw [RandParityTree.computes_iff]
    intro xy
    have hle : cF.pointwiseErr (fpeFun n hn0) xy ≤ cT.pointwiseErr (firstOne n) (xy ∘ Sum.inl) := by
      classical
      have hpt_pure : cF.pointwiseErr (fpeFun n hn0) xy =
          cF.errProb (PMF.pure xy) (fpeFun n hn0) := by
        rw [cF.errProb_eq_expect_pointwiseErr, Finset.sum_eq_single xy]
        · simp [PMF.pure_apply]
        · intro y _ hy; simp [PMF.pure_apply, hy]
        · intro h; exact (h (Finset.mem_univ xy)).elim
      rw [hpt_pure, RandParityTree.errProb_mapTree, RandParityTree.pointwiseErr_eq_sum]
      refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [ParityTree.errProb_eq_sum, Finset.sum_eq_single xy]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, liftFpeTree_eval]
        by_cases heq : T.eval (xy ∘ Sum.inl) = firstOne n (xy ∘ Sum.inl)
        · rw [heq]; unfold fpeFun fpeIndex
          by_cases hbit : xy (Sum.inr ((firstOne n (xy ∘ Sum.inl)).getD ⟨0, hn0⟩)) = 1 <;>
            simp [hbit]
        · split_ifs <;> norm_num
      · intro y _ hy; simp [PMF.pure_apply, hy]
      · intro h; exact (h (Finset.mem_univ xy)).elim
    exact hle.trans (((RandParityTree.computes_iff cT (1 / 3) (firstOne n)).mp hcT_comp)
      (xy ∘ Sum.inl))
  have hdep_cF : cF.depth ≤ cT.depth + 1 := by
    rw [RandParityTree.depth_le_iff]
    intro T' hT'
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    exact (liftFpeTree_depth_le n hn0 T).trans (Nat.add_le_add_right (RandParityTree.le_depth hT) 1)
  have hamp := amplification_trick n (α := 1 / 3) (by norm_num) (by norm_num)
  have hrc : randComplexity (1 / 3) (fpeFun n hn0) ≤ randComplexity (1 / 3) (firstOne n) + 1 := by
    rw [← hcT_dep]; exact (randComplexity_le_depth hcomp).trans hdep_cF
  have hrc_r : (randComplexity (1 / 3) (fpeFun n hn0) : ℝ) ≤
      (randComplexity (1 / 3) (firstOne n) : ℝ) + 1 := by exact_mod_cast hrc
  have hdiv : (1 : ℝ) / (1 / 3 : ℝ) = 3 := by norm_num
  rw [hdiv] at hamp
  linarith

/-- **Theorem (`theorem:separation_1`)**: For every `n ≥ 4`, the `2n`-bit function `f = FPE_n` and
product distribution `μ = Ber(1/√n)^n × Ber(1/2)^n` satisfy:
1. `S_0(f, μ) ≤ 5 = O(1)`,
2. `(1/2) log₂ n - 1 ≤ disc(f, μ)` (`Ω(log n)`),
3. `disc(f, μ) - log₂ 3 ≤ D_{1/3}(f, μ) ≤ D^×(f) ≤ R_{1/3}(f) ≤ 24 (log₂(n + 2) + log₂ 3 + 3) + 1`
   (`Θ(log n)`). -/
theorem separation_skew_vs_prodDist (n : ℕ) (hn : 4 ≤ n) :
    ∃ (f : (Fin n ⊕ Fin n → ZMod 2) → Bool) (μ : PMF (Fin n ⊕ Fin n → ZMod 2)),
      IsProductDist μ ∧
      skewComplexity 0 f μ ≤ 5 ∧
      (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) - 1 ≤ discDist f μ ∧
      discDist f μ + Real.logb 2 (1 / 3 : ℝ) ≤ (distComplexity (1 / 3) f μ : ℝ) ∧
      (distComplexity (1 / 3) f μ : ℝ) ≤ (prodDistComplexity (1 / 3) f : ℝ) ∧
      (prodDistComplexity (1 / 3) f : ℝ) ≤
        24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 3 + 3) + 1 := by
  have hn0 : 0 < n := by omega
  refine ⟨fpeFun n hn0, fpeDist n hn0, isProductDist_fpeDist n hn0, fpe_skew_le n hn,
    fpe_disc_lb n (by omega), ?_, ?_, ?_⟩
  · have h := distComplexity_ge_discDist_add_logb (ε := 1 / 3) (by norm_num) (by norm_num)
      (fpeFun n hn0) (fpeDist n hn0)
    rw [show (1 : ℝ) - 2 * (1 / 3 : ℝ) = 1 / 3 by norm_num] at h
    exact h
  · exact_mod_cast distComplexity_le_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (fpeFun n hn0) (isProductDist_fpeDist n hn0)
  · obtain ⟨ν, _, hν⟩ := exists_prodDist_eq_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (fpeFun n hn0)
    have hyao : prodDistComplexity (1 / 3) (fpeFun n hn0) ≤ randComplexity (1 / 3) (fpeFun n hn0) :=
      hν ▸ yao_minimax (by norm_num : (0 : ℝ) ≤ 1 / 3) (fpeFun n hn0) ν
    exact (by exact_mod_cast hyao : (prodDistComplexity (1 / 3) (fpeFun n hn0) : ℝ) ≤ _).trans
      (fpe_randComplexity_le n (by omega))

end FpeSeparation

end Papers.arxiv_2412_06552
