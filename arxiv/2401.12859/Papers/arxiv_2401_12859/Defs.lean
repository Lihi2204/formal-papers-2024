module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etan Basser, Nicholas Ovenhouse, and Anuj
   Sakarda, "Some Aspects of Higher Continued Fractions", arXiv:2401.12859,
   https://arxiv.org/abs/2401.12859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Comparison
public import Papers.arxiv_2401_12859.Matrices

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Higher Continued Fractions: Global Definition on $\mathbb{R}$, Recurrences, and Examples

Defines the higher continued fraction maps $r_{i,m} : \mathbb{R} \to \mathbb{R}$ and vectors
$\mathrm{CF}_m(x) = (r_{m,m}(x), \dots, r_{1,m}(x), 1)^\top$ on all of $\mathbb{R}$, proves
their fundamental finite-evaluation, convergent-limit, recursive $\Lambda_m$-multiplication, and
integer-shift identities, and verifies all concrete examples from Sections 1 and 4 of
`paper.tex`.

## Main declarations

- `Papers.arxiv_2401_12859.cfTailLen`, `Papers.arxiv_2401_12859.cfTail`: canonical finite tail
  of positive partial quotients for a rational `x : ℝ`.
- `Papers.arxiv_2401_12859.higherCF`, `Papers.arxiv_2401_12859.higherCFVec`: $r_{i,m}(x)$ and
  $\mathrm{CF}_m(x)$ for all $x \in \mathbb{R}$.
- `Papers.arxiv_2401_12859.higherCF_finEvalList`, `Papers.arxiv_2401_12859.higherCF_finEvalInt`,
  `Papers.arxiv_2401_12859.tendsto_higherCF_convergents`,
  `Papers.arxiv_2401_12859.higherCF_infEvalInt`: evaluation on finite and infinite regular
  continued fractions.
- `Papers.arxiv_2401_12859.higherCFVec_rec`, `Papers.arxiv_2401_12859.higherCF_rec`,
  `Papers.arxiv_2401_12859.higherCF_add_one`, `Papers.arxiv_2401_12859.higherCF_sub_one`,
  `Papers.arxiv_2401_12859.higherCF_eq_backwardShift`: recursive $\Lambda_m(a_1)$ identity,
  shift relations, and equivalence of the two extensions to $x < 1$.
- `Papers.arxiv_2401_12859.higherCF_m_one`, `Papers.arxiv_2401_12859.higherCFVec_m_one`,
  `Papers.arxiv_2401_12859.ex_twelve_sevenths`,
  `Papers.arxiv_2401_12859.ex_fibonacci_golden_ratio`,
  `Papers.arxiv_2401_12859.ex_lambdaMatrix_nonpos`, `Papers.arxiv_2401_12859.higherCF_neg_nat`,
  `Papers.arxiv_2401_12859.ex_neg_four_sevenths`: Section 1 and Section 4 concrete examples.

## Source correspondence

From `paper.tex`:
- Section 1 (Definition 1, lines 107–156): definition of $r_{i,m}(x)$ and $\mathrm{CF}_m(x)$,
  Remark 1, rational/irrational cases, and Examples 1–3 ($m = 1$, $12/7$, Fibonacci/golden ratio).
- Section 4 (Proposition 1, lines 412–481): extension to $\mathbb{R}$, Examples 4–6
  ($\Lambda_2(0), \Lambda_2(-4), \Lambda_3(-3)$, $r_{i,m}(-n)$, $-4/7$), shift recurrences, and
  Proposition 1.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Set Topology

namespace Papers.arxiv_2401_12859

private lemma tendsto_finset_sum_real {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Canonical Continued-Fraction Tails for Rationals -/

section RealDefinition

theorem exists_cfDigit_eq_zero_of_not_irrational {x : ℝ} (hx : ¬ Irrational x) :
    ∃ k : ℕ, cfDigit (Int.fract x) (k + 1) = 0 := by
  have hnot : ¬ ∀ n, 1 ≤ n → 1 ≤ cfDigit (Int.fract x) n := fun hfr ↦ hx (by
    have h1' : Irrational (x - ⌊x⌋) := by
      have hsub : x - ⌊x⌋ = Int.fract x := (Int.fract_eq_self.mpr ⟨Int.fract_nonneg x,
        Int.fract_lt_one x⟩).symm.trans (by rw [Int.fract]) |> fun _ ↦ rfl
      rw [← Int.fract]
      exact (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mpr hfr
    exact irrational_sub_intCast_iff.mp h1')
  push Not at hnot
  obtain ⟨n, hn1, hnlt⟩ := hnot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact ⟨k, by omega⟩

/-- Number of positive partial quotients in the fractional part of a rational `x : ℝ`
(returns `0` when `x` is irrational). -/
@[expose, nolint defsWithUnderscore]
noncomputable def cfTailLen (x : ℝ) : ℕ := by
  classical
  exact if h : Irrational x then 0 else
    Nat.find (exists_cfDigit_eq_zero_of_not_irrational h)

/-- Finite list of positive partial quotients of `Int.fract x` for a rational `x : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cfTail (x : ℝ) : List ℕ :=
  (List.range (cfTailLen x)).map fun k ↦ cfDigit (Int.fract x) (k + 1)

theorem cfTailLen_def (x : ℝ) : cfTailLen x =
    @dite ℕ (Irrational x) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun h ↦ Nat.find (exists_cfDigit_eq_zero_of_not_irrational h)) := rfl

theorem cfTail_def (x : ℝ) :
    cfTail x = (List.range (cfTailLen x)).map fun k ↦ cfDigit (Int.fract x) (k + 1) := rfl

private lemma cfTailLen_of_not_irrational {x : ℝ} (hx : ¬ Irrational x) :
    cfTailLen x = Nat.find (exists_cfDigit_eq_zero_of_not_irrational hx) := by
  classical
  simp only [cfTailLen_def, hx, dite_false]

theorem cfTail_pos {x : ℝ} (hx : ¬ Irrational x) : ∀ b ∈ cfTail x, 1 ≤ b := by
  classical
  intro b hb
  rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
  rw [List.mem_range, cfTailLen_of_not_irrational hx] at hk
  have hne : cfDigit (Int.fract x) (k + 1) ≠ 0 :=
    Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hx) hk
  omega

theorem iterate_gaussMap_cfTailLen_eq_zero {x : ℝ} (hx : ¬ Irrational x) :
    gaussMap^[cfTailLen x] (Int.fract x) = 0 := by
  classical
  have h0 : cfDigit (Int.fract x) (cfTailLen x + 1) = 0 := by
    rw [cfTailLen_of_not_irrational hx]
    exact Nat.find_spec (exists_cfDigit_eq_zero_of_not_irrational hx)
  have hmem : gaussMap^[cfTailLen x] (Int.fract x) ∈ Ico (0 : ℝ) 1 :=
    iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ _
  by_contra hne
  have hpos : 0 < gaussMap^[cfTailLen x] (Int.fract x) := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  have h1 := (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    (cfTailLen x)).mpr hpos
  omega

theorem finEvalList_cfTail_eq {x : ℝ} (hx : ¬ Irrational x) :
    finEvalList ⌊x⌋ (cfTail x) = x := by
  rw [finEvalList_def, cfTail_def, List.map_map]
  have hfold := eq_foldr_gaussBranch_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    (cfTailLen x)
  rw [iterate_gaussMap_cfTailLen_eq_zero hx, ← finEvalTail_eq_foldr] at hfold
  change (⌊x⌋ : ℝ) + finEvalTail ((List.range (cfTailLen x)).map fun i ↦
      (cfDigit (Int.fract x) (i + 1) : ℝ)) = x
  rw [← hfold, Int.floor_add_fract]

@[simp]
theorem cfTail_int (a : ℤ) : cfTail (a : ℝ) = [] := by
  classical
  have hnot : ¬ Irrational (a : ℝ) := Int.not_irrational a
  have hlen : cfTailLen (a : ℝ) = 0 := by
    rw [cfTailLen_of_not_irrational hnot, Nat.find_eq_zero]
    simp [Int.fract_intCast]
  simp [cfTail_def, hlen]

/-! ### Global Definition of $r_{i,m}(x)$ and $\mathrm{CF}_m(x)$ on $\mathbb{R}$ -/

/-- The higher continued fraction coordinate `r_{i,m}(x)` for `i, m : ℕ` and `x : ℝ`.
Defined via the finite matrix product `Λ_m(a₀) Λ_m(a₁) ⋯ Λ_m(aₙ)` when `x` is rational, and via
the convergent limit `lim_{n → ∞} r_{i,m}(xₙ)` when `x` is irrational. -/
@[expose, nolint defsWithUnderscore]
noncomputable def higherCF (i m : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then
    limUnder atTop fun n ↦
      rList i m ⌊x⌋ ((List.range n).map fun k ↦ cfDigit (Int.fract x) (k + 1))
  else rList i m ⌊x⌋ (cfTail x)

/-- The higher continued fraction vector `CF_m(x) = (r_{m,m}(x), …, r_{1,m}(x), 1)ᵀ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def higherCFVec (m : ℕ) (x : ℝ) : Fin (m + 1) → ℝ :=
  fun k ↦ higherCF (m - k.val) m x

theorem higherCF_def (i m : ℕ) (x : ℝ) :
    higherCF i m x =
      @ite ℝ (Irrational x) (Classical.propDecidable _)
        (limUnder atTop fun n ↦
          rList i m ⌊x⌋ ((List.range n).map fun k ↦ cfDigit (Int.fract x) (k + 1)))
        (rList i m ⌊x⌋ (cfTail x)) := by
  classical
  rfl

theorem higherCFVec_def (m : ℕ) (x : ℝ) (k : Fin (m + 1)) :
    higherCFVec m x k = higherCF (m - k.val) m x := rfl

@[simp]
theorem higherCF_zero (m : ℕ) (x : ℝ) : higherCF 0 m x = 1 := by
  classical
  rw [higherCF_def]
  split_ifs with hx
  · have hfr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hx
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr
    have hconst : (fun n ↦ rList 0 m ⌊x⌋
        ((List.range n).map fun k ↦ cfDigit (Int.fract x) (k + 1))) = fun _ ↦ (1 : ℝ) := by
      ext n
      refine rList_zero m ⌊x⌋ fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
      exact ha (k + 1) (by omega)
    rw [hconst, tendsto_const_nhds.limUnder_eq]
  · exact rList_zero m ⌊x⌋ (cfTail_pos hx)

@[simp]
theorem higherCFVec_last (m : ℕ) (x : ℝ) : higherCFVec m x (Fin.last m) = 1 := by
  simp [higherCFVec_def]

@[simp]
theorem higherCF_of_gt (i m : ℕ) (hi : m < i) (x : ℝ) : higherCF i m x = 0 := by
  classical
  rw [higherCF_def]
  have hr : ∀ l, rList i m ⌊x⌋ l = 0 := fun l ↦ by simp [rList_def, show ¬ (i ≤ m) by omega]
  split_ifs
  · simp [hr, tendsto_const_nhds.limUnder_eq]
  · exact hr _

@[simp]
theorem higherCF_int (i m : ℕ) (a : ℤ) (hi : i ≤ m) :
    higherCF i m (a : ℝ) = (Int.multichoose a i : ℝ) := by
  classical
  have hnot : ¬ Irrational (a : ℝ) := Int.not_irrational a
  simp only [higherCF_def, hnot, ite_false, Int.floor_intCast, cfTail_int, rList_nil i m a hi]

theorem higherCF_eq_limUnder {i m : ℕ} {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n ↦ rList i m ⌊x⌋ ((List.range n).map fun k ↦ cfDigit (Int.fract x) (k + 1)))
      atTop (𝓝 (higherCF i m x)) := by
  classical
  have hfr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hx
  have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
    (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr
  obtain ⟨L, hL⟩ := tendsto_rList_of_pos_digits i m ⌊x⌋ ha
  simp only [higherCF_def, hx, ite_true]
  rw [hL.limUnder_eq]
  exact hL

private lemma finEvalList_canonical_collapse (a₀ : ℤ) :
    ∀ n : ℕ, ∀ l : List ℕ, l.length = n → (∀ b ∈ l, 1 ≤ b) →
      ∃ (a₀' : ℤ) (l' : List ℕ),
        (∀ b ∈ l', 1 ≤ b) ∧
        (∀ hne : l' ≠ [], 2 ≤ l'.getLast hne) ∧
        finEvalList a₀ l = finEvalList a₀' l' ∧
        (∀ i m : ℕ, rList i m a₀ l = rList i m a₀' l') := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl_len hl_pos
    rcases l with _ | ⟨b, rest⟩
    · refine ⟨a₀, [], ?_, ?_, rfl, fun _ _ ↦ rfl⟩
      · intro _ h; cases h
      · intro h; exact absurd rfl h
    · by_cases hrest_nil : rest = []
      · subst hrest_nil
        by_cases hb1 : b = 1
        · subst hb1
          refine ⟨a₀ + 1, [], ?_, ?_, ?_, fun i m ↦ rList_singleton_one i m a₀⟩
          · intro _ h; cases h
          · intro h; exact absurd rfl h
          · simp [finEvalList_cons]
        · have hb2 : 2 ≤ b := by have := hl_pos b List.mem_cons_self; omega
          exact ⟨a₀, [b], hl_pos, fun _ ↦ hb2, rfl, fun _ _ ↦ rfl⟩
      · have hrest_pos : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl_pos c (List.mem_cons_of_mem b hc)
        have hdrop := List.dropLast_append_getLast hrest_nil
        by_cases hlast1 : rest.getLast hrest_nil = 1
        · have hrest_eq : rest = rest.dropLast ++ [1] := by
            nth_rw 1 [← hdrop, hlast1]
          cases hdl : rest.dropLast with
          | nil =>
            have hrest1 : rest = [1] := by rw [hrest_eq, hdl]; rfl
            subst hrest1
            have hlt : ([b + 1] : List ℕ).length < (b :: [1]).length := by simp
            obtain ⟨a₀', l', hp', hlast', hfin, hr⟩ := ih 1 (by simp [← hl_len])
              [b + 1] rfl (fun c hc ↦ by simp only [List.mem_singleton] at hc; omega)
            refine ⟨a₀', l', hp', hlast', ?_, fun i m ↦ ?_⟩
            · rw [← hfin, show b :: [1] = [] ++ [b, 1] from rfl,
                show [b + 1] = [] ++ [b + 1] from rfl, finEvalList_append_collapse]
            · rw [← hr i m, show b :: [1] = [] ++ [b, 1] from rfl,
                show [b + 1] = [] ++ [b + 1] from rfl, rList_append_collapse]
          | cons d dl' =>
            have hdl_ne : rest.dropLast ≠ [] := by rw [hdl]; exact List.cons_ne_nil d dl'
            have hdl_pos : ∀ c ∈ rest.dropLast, 1 ≤ c := fun c hc ↦
              hrest_pos c (List.mem_of_mem_dropLast hc)
            have hdl_append := List.dropLast_append_getLast hdl_ne
            let pre := b :: rest.dropLast.dropLast
            let c := rest.dropLast.getLast hdl_ne
            have hpre_c : b :: rest = pre ++ [c, 1] := by
              have h1 : rest.dropLast = rest.dropLast.dropLast ++ [c] := hdl_append.symm
              rw [hrest_eq, h1, List.append_assoc, List.singleton_append]
              simp [pre]
            let l_new := pre ++ [c + 1]
            have hlen_new : l_new.length < (b :: rest).length := by
              rw [hpre_c]; simp [l_new]
            have hl_new_pos : ∀ x ∈ l_new, 1 ≤ x := by
              intro x hx
              simp only [l_new, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · simp only [pre, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hl_pos x List.mem_cons_self
                · exact hdl_pos x (List.mem_of_mem_dropLast hx)
              · have hc1 : 1 ≤ c := hdl_pos c (List.getLast_mem _)
                omega
            obtain ⟨a₀', l', hp', hlast', hfin, hr⟩ :=
              ih l_new.length (by rw [← hl_len]; exact hlen_new) l_new rfl hl_new_pos
            refine ⟨a₀', l', hp', hlast', ?_, fun i m ↦ ?_⟩
            · rw [← hfin, hpre_c, finEvalList_append_collapse]
            · rw [← hr i m, hpre_c, rList_append_collapse]
        · have hlast2 : 2 ≤ (b :: rest).getLast (List.cons_ne_nil b rest) := by
            rw [List.getLast_cons hrest_nil]
            have h1 := hrest_pos _ (List.getLast_mem hrest_nil)
            omega
          exact ⟨a₀, b :: rest, hl_pos, fun _ ↦ hlast2, rfl, fun _ _ ↦ rfl⟩

private lemma finEvalTail_pos_lt_one_of_last_ge_two :
    ∀ {l : List ℕ}, l ≠ [] → (∀ b ∈ l, 1 ≤ b) → (∀ hne : l ≠ [], 2 ≤ l.getLast hne) →
      0 < finEvalTail (l.map (Nat.cast : ℕ → ℝ)) ∧
        finEvalTail (l.map (Nat.cast : ℕ → ℝ)) < 1 := by
  intro l hne hl hlast
  have hpos : 0 < finEvalTail (l.map (Nat.cast : ℕ → ℝ)) := by
    cases l with
    | nil => exact absurd rfl hne
    | cons b rest =>
      rw [List.map_cons, finEvalTail_cons, gaussBranch_eq_inv]
      have hb : (1 : ℝ) ≤ b := by exact_mod_cast hl b List.mem_cons_self
      have hrest : 0 ≤ finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) :=
        finEvalTail_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact Nat.cast_pos.mpr (hl c (List.mem_cons_of_mem b hc))
      positivity
  refine ⟨hpos, ?_⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [List.map_cons, finEvalTail_cons, gaussBranch_eq_inv]
    by_cases hrest : rest = []
    · subst hrest
      have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hlast hne
      simp only [List.map_nil, finEvalTail_nil, add_zero]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · have hrest_pos : 0 < finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons c tl =>
          rw [List.map_cons, finEvalTail_cons, gaussBranch_eq_inv]
          have hc : (1 : ℝ) ≤ c := by
            exact_mod_cast hl c (List.mem_cons_of_mem b List.mem_cons_self)
          have htl : 0 ≤ finEvalTail (tl.map (Nat.cast : ℕ → ℝ)) :=
            finEvalTail_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
              exact Nat.cast_pos.mpr (hl d (List.mem_cons_of_mem b (List.mem_cons_of_mem c hd)))
          positivity
      have hb : (1 : ℝ) ≤ b := by exact_mod_cast hl b List.mem_cons_self
      exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma rat_finEvalList : ∀ (l : List ℕ) (a₀ : ℤ), (∀ b ∈ l, 1 ≤ b) →
    ∃ q : ℚ, (q : ℝ) = finEvalList a₀ l
  | [], a₀, _ => ⟨a₀, by simp⟩
  | b :: rest, a₀, hl => by
    obtain ⟨q, hq⟩ := rat_finEvalList rest (b : ℤ) fun d hd ↦ hl d (List.mem_cons_of_mem b hd)
    exact ⟨a₀ + q⁻¹, by rw [finEvalList_cons, ← hq]; push_cast; rfl⟩

private lemma cfTail_finEvalList_canonical (a₀ : ℤ) (l : List ℕ) (hl : ∀ b ∈ l, 1 ≤ b)
    (hlast : ∀ hne : l ≠ [], 2 ≤ l.getLast hne) :
    ⌊finEvalList a₀ l⌋ = a₀ ∧ cfTail (finEvalList a₀ l) = l := by
  induction l generalizing a₀ with
  | nil =>
    simp
  | cons b rest ih =>
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hfr := finEvalTail_pos_lt_one_of_last_ge_two hne hl hlast
    have hx_eq : finEvalList a₀ (b :: rest) =
        (a₀ : ℝ) + finEvalTail ((b :: rest).map Nat.cast) :=
      finEvalList_def a₀ (b :: rest)
    have hfl : ⌊finEvalList a₀ (b :: rest)⌋ = a₀ := by
      rw [hx_eq, Int.floor_eq_iff]
      constructor <;> linarith
    have hfract : Int.fract (finEvalList a₀ (b :: rest)) =
        finEvalTail ((b :: rest).map Nat.cast) := by
      rw [Int.fract, hfl, hx_eq]; ring
    have hnot_irr : ¬ Irrational (finEvalList a₀ (b :: rest)) := by
      obtain ⟨q, hq⟩ := rat_finEvalList (b :: rest) a₀ hl
      rw [← hq]
      exact Rat.not_irrational q
    have hrest_pos : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    have hrest_last : ∀ hne' : rest ≠ [], 2 ≤ rest.getLast hne' := fun hne' ↦ by
      have := hlast hne
      rwa [List.getLast_cons hne'] at this
    have hgauss : gaussMap (Int.fract (finEvalList a₀ (b :: rest))) =
        Int.fract (finEvalList (b : ℤ) rest) := by
      rw [hfract, List.map_cons, finEvalTail_cons,
        show (b : ℝ) = ((b : ℤ) : ℝ) by norm_cast]
      have hrest_nonneg : 0 ≤ finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) :=
        finEvalTail_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact Nat.cast_pos.mpr (hrest_pos c hc)
      have hrest_lt : finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) < 1 := by
        by_cases hre : rest = []
        · subst hre; simp
        · exact (finEvalTail_pos_lt_one_of_last_ge_two hre hrest_pos hrest_last).2
      rw [gaussMap_gaussBranch (b : ℤ) hrest_nonneg hrest_lt]
      have hfl_rest : ⌊finEvalList (b : ℤ) rest⌋ = (b : ℤ) := by
        by_cases hre : rest = []
        · subst hre; simp
        · exact (ih (b : ℤ) hrest_pos hrest_last).1
      rw [Int.fract, hfl_rest, finEvalList_def]; ring
    have hdig1 : cfDigit (Int.fract (finEvalList a₀ (b :: rest))) 1 = b := by
      rw [cfDigit_succ, Function.iterate_zero_apply, hfract, List.map_cons, finEvalTail_cons,
        show (b : ℝ) = ((b : ℤ) : ℝ) by norm_cast]
      have hrest_nonneg : 0 ≤ finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) :=
        finEvalTail_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact Nat.cast_pos.mpr (hrest_pos c hc)
      have hrest_lt : finEvalTail (rest.map (Nat.cast : ℕ → ℝ)) < 1 := by
        by_cases hre : rest = []
        · subst hre; simp
        · exact (finEvalTail_pos_lt_one_of_last_ge_two hre hrest_pos hrest_last).2
      rw [gaussDigit_gaussBranch (b : ℤ) hrest_nonneg hrest_lt]
      simp
    have hnot_irr_rest : ¬ Irrational (finEvalList (b : ℤ) rest) := by
      obtain ⟨q, hq⟩ := rat_finEvalList rest (b : ℤ) hrest_pos
      rw [← hq]
      exact Rat.not_irrational q
    have hdig_shift : ∀ k : ℕ,
        cfDigit (Int.fract (finEvalList a₀ (b :: rest))) (k + 2) =
          cfDigit (Int.fract (finEvalList (b : ℤ) rest)) (k + 1) := fun k ↦ by
      rw [← cfDigit_gaussMap, hgauss]
    have hlen_succ : cfTailLen (finEvalList a₀ (b :: rest)) =
        cfTailLen (finEvalList (b : ℤ) rest) + 1 := by
      classical
      rw [cfTailLen_of_not_irrational hnot_irr, cfTailLen_of_not_irrational hnot_irr_rest,
        Nat.find_eq_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hdig_shift]
        exact Nat.find_spec (exists_cfDigit_eq_zero_of_not_irrational hnot_irr_rest)
      · cases k with
        | zero =>
          have hb1 := hl b List.mem_cons_self
          rw [show 0 + 1 = 1 by omega, hdig1]
          omega
        | succ k =>
          rw [hdig_shift]
          exact Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hnot_irr_rest)
            (Nat.succ_lt_succ_iff.mp hk)
    refine ⟨hfl, ?_⟩
    rw [cfTail_def, hlen_succ, List.range_succ_eq_map, List.map_cons, hdig1]
    congr 1
    have ih_tail := (ih (b : ℤ) hrest_pos hrest_last).2
    rw [cfTail_def] at ih_tail
    rw [List.map_map]
    conv_rhs => rw [← ih_tail]
    refine List.map_congr_left fun k _ ↦ ?_
    exact hdig_shift k

/-- For ANY integer `a₀ : ℤ` and ANY list `l : List ℕ` with `∀ b ∈ l, 1 ≤ b`,
`higherCF i m (finEvalList a₀ l) = rList i m a₀ l`. -/
theorem higherCF_finEvalList (i m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    higherCF i m (finEvalList a₀ l) = rList i m a₀ l := by
  classical
  obtain ⟨a₀', l', hp', hlast', hfin, hr⟩ :=
    finEvalList_canonical_collapse a₀ l.length l rfl hl
  obtain ⟨hfl, htail⟩ := cfTail_finEvalList_canonical a₀' l' hp' hlast'
  have hnot : ¬ Irrational (finEvalList a₀' l') := by
    obtain ⟨q, hq⟩ := rat_finEvalList l' a₀' hp'
    exact hq ▸ Rat.not_irrational q
  rw [hfin]
  simp only [higherCF_def, hnot, ite_false, hfl, htail, hr i m]

theorem higherCF_finEvalInt (i m : ℕ) (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    higherCF i m (finEvalInt a₀ a n) =
      rList i m a₀ ((List.range n).map fun k ↦ a (k + 1)) := by
  rw [finEvalInt_def]
  exact higherCF_finEvalList i m a₀ fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
    exact ha (k + 1) (by omega) (by rw [List.mem_range] at hk; omega)

/-- Convergence of `higherCF` along rational convergents for any irrational `x : ℝ`. -/
theorem tendsto_higherCF_convergents {i m : ℕ} {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n ↦ higherCF i m (finEvalInt ⌊x⌋ (cfDigit (Int.fract x)) n))
      atTop (𝓝 (higherCF i m x)) := by
  have hfr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hx
  have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
    (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr
  refine (higherCF_eq_limUnder hx).congr fun n ↦ ?_
  exact (higherCF_finEvalInt i m ⌊x⌋ fun j hj _ ↦ ha j hj).symm

/-- For an infinite regular continued fraction `x = infEvalInt a₀ a`, `higherCF i m x` is the
limit of `higherCF i m (finEvalInt a₀ a n)`. -/
theorem higherCF_infEvalInt (i m : ℕ) (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    Tendsto (fun n ↦ higherCF i m (finEvalInt a₀ a n))
      atTop (𝓝 (higherCF i m (infEvalInt a₀ a))) := by
  have hirr : Irrational (infEvalInt a₀ a) := irrational_infEvalInt a₀ ha
  have hfl : ⌊infEvalInt a₀ a⌋ = a₀ := by
    rw [infEvalInt_eq_add a₀ ha, Int.floor_eq_iff]
    exact ⟨by linarith [infEvalInt_zero_pos ha], by linarith [infEvalInt_zero_lt_one ha]⟩
  have hfract : Int.fract (infEvalInt a₀ a) = infEvalInt 0 a := by
    rw [Int.fract, hfl, infEvalInt_eq_add a₀ ha]; ring
  have hdig : ∀ k, 1 ≤ k → cfDigit (Int.fract (infEvalInt a₀ a)) k = a k := fun k hk ↦ by
    rw [hfract]; exact cfDigit_infEvalInt_zero ha hk
  refine (tendsto_higherCF_convergents hirr).congr fun n ↦ ?_
  rw [hfl]
  congr 1
  exact finEvalInt_congr a₀ fun j hj _ ↦ hdig j hj

/-! ### Recursive Matrix Action, Shift Recurrences, and Positivity -/

/-- Lower bound `(Int.multichoose ⌊x⌋ i : ℝ) ≤ higherCF i m x` (in particular
`1 ≤ higherCF i m x`) for all `1 ≤ x` and `i ≤ m`. -/
theorem multichoose_le_higherCF (i m : ℕ) {x : ℝ} (hx : 1 ≤ x) (hi : i ≤ m) :
    (Int.multichoose ⌊x⌋ i : ℝ) ≤ higherCF i m x := by
  have hfl : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  by_cases hirr : Irrational x
  · have hfr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hirr
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr
    have hconv := higherCF_eq_limUnder (i := i) (m := m) hirr
    refine ge_of_tendsto hconv (Eventually.of_forall fun n ↦ ?_)
    refine multichoose_le_rList_of_one_le i m hfl (fun b hb ↦ ?_) hi
    rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
    exact ha (k + 1) (by omega)
  · simp only [higherCF_def, hirr, ite_false]
    exact multichoose_le_rList_of_one_le i m hfl (cfTail_pos hirr) hi

theorem one_le_higherCF_of_one_le (i m : ℕ) {x : ℝ} (hx : 1 ≤ x) (hi : i ≤ m) :
    1 ≤ higherCF i m x := by
  have hfl : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
  have hn₀ : 1 ≤ n₀ := by omega
  have h1 : (1 : ℝ) ≤ Int.multichoose ⌊x⌋ i := by
    rw [hn₀_eq, int_multichoose_natCast]
    exact_mod_cast nat_multichoose_pos hn₀ i
  exact le_trans h1 (multichoose_le_higherCF i m hx hi)

theorem higherCF_pos_of_one_le (i m : ℕ) {x : ℝ} (hx : 1 ≤ x) (hi : i ≤ m) :
    0 < higherCF i m x :=
  lt_of_lt_of_le zero_lt_one (one_le_higherCF_of_one_le i m hx hi)

/-- Recursive relation for `higherCFVec` when `x` is not an integer (`Int.fract x ≠ 0`):
letting `x' = (Int.fract x)⁻¹ > 1`,
`CF_m(x) = (r_{m,m}(x'))⁻¹ • Λ_m(⌊x⌋) *ᵥ CF_m(x')`. -/
theorem higherCFVec_rec (m : ℕ) {x : ℝ} (hx_not_int : Int.fract x ≠ 0) :
    let x' := (Int.fract x)⁻¹
    higherCFVec m x = (higherCF m m x')⁻¹ •
      (((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x')) := by
  classical
  intro x'
  have hx_fr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx_not_int)
  have hx'_gt_one : 1 < x' := (one_lt_inv₀ hx_fr_pos).mpr (Int.fract_lt_one x)
  have hx'_fl_pos : 1 ≤ ⌊x'⌋ := Int.le_floor.mpr (by exact_mod_cast hx'_gt_one.le)
  have hx'_eq : Int.fract x' = gaussMap (Int.fract x) := by
    rw [gaussMap_eq_fract_inv]
  have hx'_fl : ⌊x'⌋ = (cfDigit (Int.fract x) 1 : ℤ) := by
    rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv, Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (by positivity))]
  have hdig_shift : ∀ k : ℕ,
      cfDigit (Int.fract x') (k + 1) = cfDigit (Int.fract x) (k + 2) := fun k ↦ by
    rw [hx'_eq, cfDigit_gaussMap]
  have hb_pos : 1 ≤ cfDigit (Int.fract x) 1 :=
    (one_le_cfDigit_succ_iff ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ 0).mpr hx_fr_pos
  have hrm_pos : 0 < higherCF m m x' := higherCF_pos_of_one_le m m hx'_gt_one.le le_rfl
  by_cases hirr : Irrational x
  · have hirr_fr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hirr
    have hirr' : Irrational x' := hirr_fr.inv
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hirr_fr
    have hfr' : Irrational (Int.fract x') := irrational_sub_intCast_iff.mpr hirr'
    have ha' : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x') k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x', Int.fract_lt_one x'⟩).mp hfr'
    ext k
    let l : ℕ → List ℕ := fun n ↦ (List.range n).map fun j ↦ cfDigit (Int.fract x') (j + 1)
    have hl_pos : ∀ n c, c ∈ l n → 1 ≤ c := fun n c hc ↦ by
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      exact ha' (j + 1) (by omega)
    have hlist_succ : ∀ n : ℕ,
        (List.range (n + 1)).map (fun j ↦ cfDigit (Int.fract x) (j + 1)) =
          cfDigit (Int.fract x) 1 :: l n := fun n ↦ by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      exact (hdig_shift j).symm
    have hlhs : Tendsto (fun n ↦ cfVecList m ⌊x⌋ (cfDigit (Int.fract x) 1 :: l n) k)
        atTop (𝓝 (higherCFVec m x k)) := by
      have hconv := (higherCF_eq_limUnder (i := m - k.val) (m := m) hirr).comp
        (tendsto_add_atTop_nat 1)
      refine hconv.congr fun n ↦ ?_
      change rList (m - k.val) m ⌊x⌋
          ((List.range (n + 1)).map fun j ↦ cfDigit (Int.fract x) (j + 1)) =
        cfVecList m ⌊x⌋ (cfDigit (Int.fract x) 1 :: l n) k
      rw [hlist_succ n, rList_def]
      have hklt := k.isLt
      simp only [show m - k.val ≤ m by omega, dite_true]
      congr 1; ext; simp; omega
    have hrhs_vec : ∀ j : Fin (m + 1),
        Tendsto (fun n ↦ cfVecList m (cfDigit (Int.fract x) 1 : ℤ) (l n) j)
          atTop (𝓝 (higherCFVec m x' j)) := fun j ↦ by
      have hconv := higherCF_eq_limUnder (i := m - j.val) (m := m) hirr'
      refine hconv.congr fun n ↦ ?_
      rw [← hx'_fl, cfVecList_eq_rList]
    have hrhs_den : Tendsto (fun n ↦ rList m m (cfDigit (Int.fract x) 1 : ℤ) (l n))
        atTop (𝓝 (higherCF m m x')) := by
      have hconv := higherCF_eq_limUnder (i := m) (m := m) hirr'
      refine hconv.congr fun n ↦ ?_
      rw [← hx'_fl]
    have hrhs : Tendsto (fun n ↦ cfVecList m ⌊x⌋ (cfDigit (Int.fract x) 1 :: l n) k)
        atTop (𝓝 (((higherCF m m x')⁻¹ •
          (((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))) k)) := by
      have hmul : Tendsto (fun n ↦
          (((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec
            (cfVecList m (cfDigit (Int.fract x) 1 : ℤ) (l n))) k)
          atTop (𝓝 ((((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec
            (higherCFVec m x')) k)) := by
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finset_sum_real Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hrhs_vec j)
      have hcomb := (hrhs_den.inv₀ hrm_pos.ne').mul hmul
      refine hcomb.congr fun n ↦ ?_
      rw [cfVecList_cons m ⌊x⌋ hb_pos (hl_pos n)]
      rfl
    exact tendsto_nhds_unique hlhs hrhs
  · have hnot' : ¬ Irrational x' := fun hirr' ↦ hirr (by
      have h1 : Irrational (Int.fract x) := by
        simpa [x'] using hirr'.inv
      have h1' : Irrational (x - ⌊x⌋) := h1
      exact irrational_sub_intCast_iff.mp h1')
    have hlen_succ : cfTailLen x = cfTailLen x' + 1 := by
      rw [cfTailLen_of_not_irrational hirr, cfTailLen_of_not_irrational hnot', Nat.find_eq_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [← hdig_shift]
        exact Nat.find_spec (exists_cfDigit_eq_zero_of_not_irrational hnot')
      · cases k with
        | zero =>
          rw [show 0 + 1 = 1 by omega]
          exact Nat.ne_of_gt hb_pos
        | succ k =>
          rw [← hdig_shift]
          exact Nat.find_min (exists_cfDigit_eq_zero_of_not_irrational hnot')
            (Nat.succ_lt_succ_iff.mp hk)
    have htail_eq : cfTail x = cfDigit (Int.fract x) 1 :: cfTail x' := by
      rw [cfTail_def, hlen_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      rw [cfTail_def]
      refine List.map_congr_left fun k _ ↦ ?_
      exact (hdig_shift k).symm
    have hvec_x : higherCFVec m x = cfVecList m ⌊x⌋ (cfTail x) := by
      ext k
      simp only [higherCFVec_def, higherCF_def, hirr, ite_false, cfVecList_eq_rList]
    have hvec_x' : higherCFVec m x' = cfVecList m ⌊x'⌋ (cfTail x') := by
      ext k
      simp only [higherCFVec_def, higherCF_def, hnot', ite_false, cfVecList_eq_rList]
    have hrm_eq : higherCF m m x' = rList m m ⌊x'⌋ (cfTail x') := by
      simp only [higherCF_def, hnot', ite_false]
    rw [hvec_x, htail_eq, cfVecList_cons m ⌊x⌋ hb_pos (cfTail_pos hnot'), hrm_eq, ← hx'_fl,
      ← hvec_x']

theorem higherCF_rec (i m : ℕ) {x : ℝ} (hi : i ≤ m) (hx_not_int : Int.fract x ≠ 0) :
    let x' := (Int.fract x)⁻¹
    higherCF i m x =
      (((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
          ⟨m - i, by omega⟩ /
        higherCF m m x' := by
  intro x'
  have h := congrFun (higherCFVec_rec m hx_not_int) ⟨m - i, by omega⟩
  dsimp only [higherCFVec_def, Pi.smul_apply, smul_eq_mul] at h
  rw [show m - (⟨m - i, by omega⟩ : Fin (m + 1)).val = i by simp; omega] at h
  rw [h, inv_mul_eq_div]

private lemma rList_add_one (i m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) (hi : i ≤ m) :
    rList i m (a₀ + 1) l = ∑ k ∈ Finset.range (i + 1), rList k m a₀ l := by
  have hmat : cfMatrixList m (a₀ + 1) l =
      (upperOnesMatrix m).map (Int.castRingHom ℝ) * cfMatrixList m a₀ l := by
    simp only [cfMatrixList_def, ← upperOnesMatrix_mul_lambdaMatrix, Matrix.mul_assoc]
    exact Matrix.map_mul
  have hlast : cfMatrixList m (a₀ + 1) l (Fin.last m) 0 =
      cfMatrixList m a₀ l (Fin.last m) 0 := by
    rw [hmat, Matrix.mul_apply]
    have hs : (∑ k : Fin (m + 1),
        ((upperOnesMatrix m).map (Int.castRingHom ℝ)) (Fin.last m) k *
          cfMatrixList m a₀ l k 0) =
        ∑ k : Fin (m + 1), if k = Fin.last m then cfMatrixList m a₀ l (Fin.last m) 0 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.map_apply, Int.coe_castRingHom, upperOnesMatrix_apply]
      by_cases hk : k = Fin.last m
      · subst hk; simp
      · have hnot : ¬ (Fin.last m ≤ k) := by
          rw [Fin.le_iff_val_le_val, Fin.val_last]
          have := k.isLt
          intro hle; apply hk; ext; simp; omega
        simp [hk, hnot]
    rw [hs, Finset.sum_ite_eq']
    simp
  have hden_pos : 0 < cfMatrixList m a₀ l (Fin.last m) 0 :=
    cfMatrixList_last_zero_pos m a₀ hl
  simp only [rList_def, hi, dite_true, cfVecList_def]
  rw [hlast]
  have hrow : cfMatrixList m (a₀ + 1) l ⟨m - i, by omega⟩ 0 =
      ∑ k ∈ Finset.range (i + 1), cfMatrixList m a₀ l ⟨m - k, by omega⟩ 0 := by
    rw [hmat, Matrix.mul_apply]
    have hbi : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ m - i ≤ j.val),
        cfMatrixList m a₀ l j 0 =
        ∑ k ∈ Finset.range (i + 1), cfMatrixList m a₀ l ⟨m - k, by omega⟩ 0 := by
      refine Finset.sum_bij (fun j _ ↦ m - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hj1 := j₁.isLt; have hj2 := j₂.isLt
        ext; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨m - k, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp; omega
        · simp; omega
      · intro j hj
        congr 1; ext; simp; omega
    rw [← hbi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.map_apply, Int.coe_castRingHom, upperOnesMatrix_apply]
    have hle : (⟨m - i, by omega⟩ : Fin (m + 1)) ≤ j ↔ m - i ≤ j.val := by
      rw [Fin.le_iff_val_le_val]
    split_ifs <;> simp_all
  rw [hrow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [show k ≤ m by omega, dite_true, div_eq_mul_inv]

/-- Shift recurrence for `x + 1`: $r_{i,m}(x + 1) = \sum_{k=0}^i r_{k,m}(x)$ for all `i ≤ m`
and `x : ℝ`. -/
theorem higherCF_add_one (i m : ℕ) (x : ℝ) (hi : i ≤ m) :
    higherCF i m (x + 1) = ∑ k ∈ Finset.range (i + 1), higherCF k m x := by
  classical
  have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := by simp [Int.floor_add_one]
  have hfr : Int.fract (x + 1) = Int.fract x := Int.fract_add_one x
  have hirr_iff : Irrational (x + 1) ↔ Irrational x := by
    simpa using irrational_add_natCast_iff (n := 1) (x := x)
  by_cases hirr : Irrational x
  · have hirr1 : Irrational (x + 1) := hirr_iff.mpr hirr
    have hconv1 := higherCF_eq_limUnder (i := i) (m := m) hirr1
    have hconv_sum : Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (i + 1),
          rList k m ⌊x⌋ ((List.range n).map fun j ↦ cfDigit (Int.fract x) (j + 1)))
        atTop (𝓝 (∑ k ∈ Finset.range (i + 1), higherCF k m x)) :=
      tendsto_finset_sum_real _ fun k _ ↦ higherCF_eq_limUnder hirr
    have hfr_irr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hirr
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr_irr
    have hconv_eq : Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (i + 1),
          rList k m ⌊x⌋ ((List.range n).map fun j ↦ cfDigit (Int.fract x) (j + 1)))
        atTop (𝓝 (higherCF i m (x + 1))) := by
      refine hconv1.congr fun n ↦ ?_
      rw [hfl, hfr, rList_add_one i m ⌊x⌋ (fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
        exact ha (j + 1) (by omega)) hi]
    exact tendsto_nhds_unique hconv_eq hconv_sum
  · have hirr1 : ¬ Irrational (x + 1) := fun h ↦ hirr (hirr_iff.mp h)
    have hlen : cfTailLen (x + 1) = cfTailLen x := by
      rw [cfTailLen_of_not_irrational hirr1, cfTailLen_of_not_irrational hirr]
      simp only [hfr]
    have htail : cfTail (x + 1) = cfTail x := by
      simp only [cfTail_def, hlen, hfr]
    simp only [higherCF_def, hirr1, hirr, ite_false, hfl, htail]
    exact rList_add_one i m ⌊x⌋ (cfTail_pos hirr) hi

/-- Shift recurrence for `x - 1`: $r_{i,m}(x - 1) = r_{i,m}(x) - r_{i-1,m}(x)$ for all
`0 < i`, `i ≤ m`, and `x : ℝ`. -/
theorem higherCF_sub_one (i m : ℕ) (x : ℝ) (hi0 : 0 < i) (hi : i ≤ m) :
    higherCF i m (x - 1) = higherCF i m x - higherCF (i - 1) m x := by
  rcases i with _ | k
  · omega
  · have h1 := higherCF_add_one (k + 1) m (x - 1) hi
    have h2 := higherCF_add_one k m (x - 1) (by omega)
    rw [sub_add_cancel] at h1 h2
    rw [Nat.add_sub_cancel, h1, h2, Finset.sum_range_succ]
    ring

end RealDefinition

/-! ### Concrete Examples from Sections 1 and 4 -/

section Examples

private lemma rList_m_one (a₀ : ℤ) : ∀ (l : List ℕ), (∀ b ∈ l, 1 ≤ b) →
    rList 1 1 a₀ l = finEvalList a₀ l
  | [], _ => by simp
  | b :: rest, hl => by
    have hb : 1 ≤ b := hl b List.mem_cons_self
    have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    have ih := rList_m_one (b : ℤ) rest hrest
    rw [rList_cons 1 1 a₀ hb le_rfl hrest, finEvalList_cons]
    have hvec : cfVecList 1 (b : ℤ) rest = ![rList 1 1 (b : ℤ) rest, 1] := by
      ext k
      fin_cases k
      · simp [rList_m]
      · exact cfVecList_last 1 (b : ℤ) hrest
    rw [hvec]
    have hdot : Matrix.mulVec ((lambdaMatrix 1 a₀).map (Int.castRingHom ℝ))
        ![rList 1 1 (b : ℤ) rest, 1] ⟨1 - 1, by omega⟩ =
        (a₀ : ℝ) * rList 1 1 (b : ℤ) rest + 1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        lambdaMatrix_apply]
      rw [Fin.sum_univ_two]
      norm_num
    rw [hdot]
    have hpos : 0 < rList 1 1 (b : ℤ) rest :=
      rList_pos_of_one_le 1 1 (by exact_mod_cast hb) hrest le_rfl
    rw [ih] at hpos ⊢
    field_simp [hpos.ne']

/-- **Section 1, Example 1**: for `m = 1`, `r_{1,1}(x) = x` for all `x : ℝ`. -/
theorem higherCF_m_one (x : ℝ) : higherCF 1 1 x = x := by
  classical
  by_cases hirr : Irrational x
  · have hfr : Irrational (Int.fract x) := irrational_sub_intCast_iff.mpr hirr
    have ha : ∀ k, 1 ≤ k → 1 ≤ cfDigit (Int.fract x) k :=
      (irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hfr
    have hconv1 := higherCF_eq_limUnder (i := 1) (m := 1) hirr
    have hx_eq : infEvalInt ⌊x⌋ (cfDigit (Int.fract x)) = x := by
      have h0 : Int.fract x = infEvalInt 0 (cfDigit (Int.fract x)) :=
        eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ ha
      have hadd := infEvalInt_eq_add ⌊x⌋ ha
      rw [← h0, Int.floor_add_fract] at hadd
      exact hadd
    have hconv2 : Tendsto
        (fun n ↦ finEvalInt ⌊x⌋ (cfDigit (Int.fract x)) n) atTop (𝓝 x) := by
      have h := tendsto_finEvalInt ⌊x⌋ ha
      change Tendsto (fun n ↦ finEvalInt ⌊x⌋ (cfDigit (Int.fract x)) n) atTop
        (𝓝 (infEvalInt ⌊x⌋ (cfDigit (Int.fract x)))) at h
      rwa [hx_eq] at h
    have heq : (fun n ↦ rList 1 1 ⌊x⌋
        ((List.range n).map fun k ↦ cfDigit (Int.fract x) (k + 1))) =
        fun n ↦ finEvalInt ⌊x⌋ (cfDigit (Int.fract x)) n := by
      ext n
      rw [finEvalInt_def]
      exact rList_m_one ⌊x⌋ _ fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
        exact ha (k + 1) (by omega)
    rw [heq] at hconv1
    exact tendsto_nhds_unique hconv1 hconv2
  · simp only [higherCF_def, hirr, ite_false]
    rw [rList_m_one ⌊x⌋ (cfTail x) (cfTail_pos hirr), finEvalList_cfTail_eq hirr]

/-- **Section 1, Example 2**: $12/7 = [1; 1, 2, 2]$,
$\Lambda_2(1)^2 \Lambda_2(2)^2 =
\begin{pmatrix} 61 & 36 & 14 \\ 47 & 28 & 11 \\ 25 & 15 & 6 \end{pmatrix}$,
and $(r_{2,2}(12/7), r_{1,2}(12/7), r_{0,2}(12/7)) = (61/25, 47/25, 1)$. -/
theorem ex_twelve_sevenths :
    finEvalList 1 [1, 2, 2] = (12 / 7 : ℝ) ∧
    lambdaMatrix 2 1 ^ 2 * lambdaMatrix 2 2 ^ 2 = !![61, 36, 14; 47, 28, 11; 25, 15, 6] ∧
    higherCF 2 2 (12 / 7 : ℝ) = 61 / 25 ∧
    higherCF 1 2 (12 / 7 : ℝ) = 47 / 25 ∧
    higherCF 0 2 (12 / 7 : ℝ) = 1 := by
  have hfin : finEvalList 1 [1, 2, 2] = (12 / 7 : ℝ) := by
    norm_num [finEvalList_cons, finEvalList_nil]
  have hmat : lambdaMatrix 2 1 ^ 2 * lambdaMatrix 2 2 ^ 2 =
      !![61, 36, 14; 47, 28, 11; 25, 15, 6] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hprod : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 2, 2] =
      !![61, 36, 14; 47, 28, 11; 25, 15, 6] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hr2 : higherCF 2 2 (12 / 7 : ℝ) = 61 / 25 := by
    rw [← hfin, higherCF_finEvalList 2 2 1 (by simp)]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hprod]
    norm_num
  have hr1 : higherCF 1 2 (12 / 7 : ℝ) = 47 / 25 := by
    rw [← hfin, higherCF_finEvalList 1 2 1 (by simp)]
    simp only [rList_def, show 1 ≤ 2 by omega, dite_true, cfVecList_def, cfMatrixList_def, hprod]
    norm_num
  exact ⟨hfin, hmat, hr2, hr1, by simp⟩

private lemma two_mul_cos_two_pi_div_seven_poly :
    let c := 2 * Real.cos (2 * (Real.pi / 7))
    c ^ 3 + c ^ 2 - 2 * c - 1 = 0 := by
  intro c
  set θ := Real.pi / 7
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have h7θ : Real.sin (7 * θ) = 0 := by
    rw [show 7 * θ = Real.pi by dsimp [θ]; ring, Real.sin_pi]
  have hid1 : 2 * Real.sin θ * Real.cos (2 * θ) = Real.sin (3 * θ) - Real.sin θ := by
    have ha := Real.sin_add θ (2 * θ)
    have hs := Real.sin_sub (2 * θ) θ
    rw [show θ + 2 * θ = 3 * θ by ring] at ha
    rw [show 2 * θ - θ = θ by ring] at hs
    linarith
  have hid2 : 2 * Real.sin θ * Real.cos (4 * θ) = Real.sin (5 * θ) - Real.sin (3 * θ) := by
    have ha := Real.sin_add θ (4 * θ)
    have hs := Real.sin_sub (4 * θ) θ
    rw [show θ + 4 * θ = 5 * θ by ring] at ha
    rw [show 4 * θ - θ = 3 * θ by ring] at hs
    linarith
  have hid3 : 2 * Real.sin θ * Real.cos (6 * θ) = Real.sin (7 * θ) - Real.sin (5 * θ) := by
    have ha := Real.sin_add θ (6 * θ)
    have hs := Real.sin_sub (6 * θ) θ
    rw [show θ + 6 * θ = 7 * θ by ring] at ha
    rw [show 6 * θ - θ = 5 * θ by ring] at hs
    linarith
  have hsum_sin : Real.sin θ * (2 * Real.cos (2 * θ) + 2 * Real.cos (4 * θ) +
      2 * Real.cos (6 * θ) + 1) = 0 := by
    linarith [hid1, hid2, hid3, h7θ]
  have hsum : 2 * Real.cos (2 * θ) + 2 * Real.cos (4 * θ) + 2 * Real.cos (6 * θ) + 1 = 0 :=
    (mul_eq_zero.mp hsum_sin).resolve_left hsin_pos.ne'
  have hcos4 : 2 * Real.cos (4 * θ) = c ^ 2 - 2 := by
    have := Real.cos_two_mul (2 * θ)
    rw [show 2 * (2 * θ) = 4 * θ by ring] at this
    dsimp [c]; linarith [this]
  have hcos6 : 2 * Real.cos (6 * θ) = c ^ 3 - 3 * c := by
    have := Real.cos_three_mul (2 * θ)
    rw [show 3 * (2 * θ) = 6 * θ by ring] at this
    dsimp [c]; linarith [this]
  dsimp [c] at hcos4 hcos6 ⊢
  linarith

/-- **Section 1, Example 3**: Fibonacci ratios $f_{n+2}/f_{n+1} = [1; 1, \dots, 1]$ ($n$ ones
after $1$), the first six values $3, 2, 14/6, 31/14, 70/31, 157/70$ of $r_{2,2}(x_n)$, and the
golden-ratio limit $r_{2,2}(\varphi) = 4\cos^2(\pi/7) - 1$. -/
theorem ex_fibonacci_golden_ratio :
    (∀ n : ℕ, finEvalInt 1 (fun _ ↦ 1) n = (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ)) ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 1) = 3 ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 2) = 2 ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 3) = 14 / 6 ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 4) = 31 / 14 ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 5) = 70 / 31 ∧
    higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 6) = 157 / 70 ∧
    higherCF 2 2 ((1 + √5) / 2) = 4 * Real.cos (Real.pi / 7) ^ 2 - 1 := by
  have hfib_seq : ∀ n : ℕ,
      cfDenSeq (fun _ ↦ 1) n = Nat.fib (n + 1) ∧
      cfNumSeqInt 1 (fun _ ↦ 1) n = (Nat.fib (n + 2) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp [Nat.fib_one, Nat.fib_two]
      · simp [Nat.fib_add_two]
      · have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        rw [cfDenSeq_add_two, cfNumSeqInt_add_two, ih1.1, ih0.1, ih1.2, ih0.2,
          show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, one_mul, Nat.cast_one,
          one_mul]
        constructor
        · have hf := Nat.fib_add_two (n := k + 1)
          rw [show k + 1 + 1 + 1 = k + 1 + 2 by omega, hf]
          ring
        · have hf := Nat.fib_add_two (n := k + 2)
          rw [show k + 1 + 1 + 2 = k + 2 + 2 by omega, hf]
          push_cast; ring
  have hfin_fib : ∀ n : ℕ,
      finEvalInt 1 (fun _ ↦ 1) n = (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) := fun n ↦ by
    rw [finEvalInt_eq_div 1 (fun _ _ _ ↦ le_rfl), (hfib_seq n).1, (hfib_seq n).2,
      Int.cast_natCast]
  have hm1 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1] = !![3, 2, 1; 2, 2, 1; 1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hm2 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 1] = !![6, 5, 3; 5, 4, 2; 3, 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hm3 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 1, 1] =
      !![14, 11, 6; 11, 9, 5; 6, 5, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hm4 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 1, 1, 1] =
      !![31, 25, 14; 25, 20, 11; 14, 11, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hm5 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 1, 1, 1, 1] =
      !![70, 56, 31; 56, 45, 25; 31, 25, 14] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hm6 : lambdaMatrix 2 1 * prodLambdaMatrix 2 [1, 1, 1, 1, 1, 1] =
      !![157, 126, 70; 126, 101, 56; 70, 56, 31] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hl1 : (List.range 1).map (fun _ ↦ (1 : ℕ)) = [1] := rfl
  have hl2 : (List.range 2).map (fun _ ↦ (1 : ℕ)) = [1, 1] := rfl
  have hl3 : (List.range 3).map (fun _ ↦ (1 : ℕ)) = [1, 1, 1] := rfl
  have hl4 : (List.range 4).map (fun _ ↦ (1 : ℕ)) = [1, 1, 1, 1] := rfl
  have hl5 : (List.range 5).map (fun _ ↦ (1 : ℕ)) = [1, 1, 1, 1, 1] := rfl
  have hl6 : (List.range 6).map (fun _ ↦ (1 : ℕ)) = [1, 1, 1, 1, 1, 1] := rfl
  have h1 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 1) = 3 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl1]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm1]
    norm_num
  have h2 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 2) = 2 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl2]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm2]
    norm_num
  have h3 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 3) = 14 / 6 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl3]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm3]
    norm_num
  have h4 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 4) = 31 / 14 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl4]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm4]
    norm_num
  have h5 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 5) = 70 / 31 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl5]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm5]
    norm_num
  have h6 : higherCF 2 2 (finEvalInt 1 (fun _ ↦ 1) 6) = 157 / 70 := by
    rw [higherCF_finEvalInt 2 2 1 (fun _ _ _ ↦ le_rfl), hl6]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hm6]
    norm_num
  have hphi : higherCF 2 2 ((1 + √5) / 2) = 4 * Real.cos (Real.pi / 7) ^ 2 - 1 := by
    set φ : ℝ := (1 + √5) / 2
    have hsqrt5_lo : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt5_hi : √5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hφ_gt : 1 < φ := by dsimp [φ]; linarith
    have hφ_lt : φ < 2 := by dsimp [φ]; linarith
    have hfl : ⌊φ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr_ne : Int.fract φ ≠ 0 := by
      rw [Int.fract, hfl, Int.cast_one]
      linarith
    have hfr_inv : (Int.fract φ)⁻¹ = φ := by
      rw [Int.fract, hfl, Int.cast_one]
      have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hmul : (φ - 1) * φ = 1 := by dsimp [φ]; nlinarith [hsq]
      exact inv_eq_of_mul_eq_one_right hmul
    have hrec := higherCFVec_rec 2 hfr_ne
    dsimp only at hrec
    rw [hfr_inv, hfl] at hrec
    set r₂ := higherCF 2 2 φ
    set r₁ := higherCF 1 2 φ
    have hr₂_ge : 1 ≤ r₂ := one_le_higherCF_of_one_le 2 2 hφ_gt.le (by omega)
    have hr₂_ne : r₂ ≠ 0 := by linarith
    have hcomp0 := congrFun hrec 0
    have hcomp1 := congrFun hrec 1
    simp only [higherCFVec_def, Fin.val_zero, tsub_zero, Fin.val_one, show 2 - 1 = 1 by omega,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, lambdaMatrix_apply] at hcomp0 hcomp1
    rw [Fin.sum_univ_three] at hcomp0 hcomp1
    norm_num [int_multichoose_one, int_multichoose_zero_right] at hcomp0 hcomp1
    have hr₂_eq : r₂ = r₂⁻¹ * (r₂ + r₁ + 1) := by linarith [hcomp0]
    have hr₁_eq : r₁ = r₂⁻¹ * (r₂ + r₁) := by linarith [hcomp1]
    have heq2 : r₂ ^ 2 = r₂ + r₁ + 1 := by
      calc r₂ ^ 2 = r₂ * r₂ := by ring
        _ = r₂ * (r₂⁻¹ * (r₂ + r₁ + 1)) := by rw [← hr₂_eq]
        _ = r₂ + r₁ + 1 := by field_simp [hr₂_ne]
    have heq1 : r₂ * r₁ = r₂ + r₁ := by
      calc r₂ * r₁ = r₂ * (r₂⁻¹ * (r₂ + r₁)) := by rw [← hr₁_eq]
        _ = r₂ + r₁ := by field_simp [hr₂_ne]
    have hr₂_poly : r₂ ^ 3 - 2 * r₂ ^ 2 - r₂ + 1 = 0 := by
      nlinarith [heq1, heq2]
    have hr₂_gt_two : 2 < r₂ := by
      by_contra hle
      push Not at hle
      by_cases heq : r₂ = 2
      · rw [heq] at hr₂_poly; norm_num at hr₂_poly
      · have hlt2 : r₂ < 2 := lt_of_le_of_ne hle heq
        have h1 : r₂ ^ 2 * (r₂ - 2) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
        have h2 : r₂ ^ 3 - 2 * r₂ ^ 2 - r₂ + 1 = r₂ ^ 2 * (r₂ - 2) - (r₂ - 1) := by ring
        linarith
    set μ := 4 * Real.cos (Real.pi / 7) ^ 2 - 1
    have hμ_gt_two : 2 < μ := by
      have hcos_lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 7) :=
        Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      have hcos_pos : 0 < Real.cos (Real.pi / 6) := by
        rw [Real.cos_pi_div_six]; positivity
      have hsq_lt : Real.cos (Real.pi / 6) ^ 2 < Real.cos (Real.pi / 7) ^ 2 :=
        sq_lt_sq' (by linarith) hcos_lt
      rw [Real.cos_pi_div_six] at hsq_lt
      have h34 : (3 / 4 : ℝ) = (√3 / 2) ^ 2 := by
        have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [h3]
      dsimp [μ]; linarith
    have hμ_poly : μ ^ 3 - 2 * μ ^ 2 - μ + 1 = 0 := by
      have hcos2 : μ = 2 * Real.cos (2 * (Real.pi / 7)) + 1 := by
        have := Real.cos_two_mul (Real.pi / 7)
        dsimp [μ]; linarith
      rw [hcos2]
      have hcubic := two_mul_cos_two_pi_div_seven_poly
      dsimp only at hcubic
      linarith [hcubic,
        show (2 * Real.cos (2 * (Real.pi / 7)) + 1) ^ 3 -
            2 * (2 * Real.cos (2 * (Real.pi / 7)) + 1) ^ 2 -
            (2 * Real.cos (2 * (Real.pi / 7)) + 1) + 1 =
            (2 * Real.cos (2 * (Real.pi / 7))) ^ 3 +
            (2 * Real.cos (2 * (Real.pi / 7))) ^ 2 -
            2 * (2 * Real.cos (2 * (Real.pi / 7))) - 1 by ring]
    have hdiff_mul : (r₂ - μ) * (r₂ ^ 2 + r₂ * μ + μ ^ 2 - 2 * (r₂ + μ) - 1) = 0 := by
      calc (r₂ - μ) * (r₂ ^ 2 + r₂ * μ + μ ^ 2 - 2 * (r₂ + μ) - 1)
          = (r₂ ^ 3 - 2 * r₂ ^ 2 - r₂ + 1) - (μ ^ 3 - 2 * μ ^ 2 - μ + 1) := by ring
        _ = 0 := by rw [hr₂_poly, hμ_poly, sub_zero]
    have hprod_gt : 4 < r₂ * μ := by
      have h1 : 4 < 2 * μ := by linarith
      have h2 : 2 * μ < r₂ * μ := mul_lt_mul_of_pos_right hr₂_gt_two (by linarith)
      linarith
    have hsq1 : 0 < r₂ * (r₂ - 2) := mul_pos (by linarith) (by linarith)
    have hsq2 : 0 < μ * (μ - 2) := mul_pos (by linarith) (by linarith)
    have hpos_fac : 0 < r₂ ^ 2 + r₂ * μ + μ ^ 2 - 2 * (r₂ + μ) - 1 := by
      linarith [show r₂ ^ 2 + r₂ * μ + μ ^ 2 - 2 * (r₂ + μ) - 1 =
        r₂ * (r₂ - 2) + μ * (μ - 2) + (r₂ * μ - 1) by ring]
    linarith [(mul_eq_zero.mp hdiff_mul).resolve_right hpos_fac.ne']
  exact ⟨hfin_fib, h1, h2, h3, h4, h5, h6, hphi⟩

/-- **Section 4, Example 4**: explicit matrices $\Lambda_2(0)$, $\Lambda_2(-4)$, and
$\Lambda_3(-3)$. -/
theorem ex_lambdaMatrix_nonpos :
    lambdaMatrix 2 0 = !![0, 0, 1; 0, 1, 0; 1, 0, 0] ∧
    lambdaMatrix 2 (-4) = !![6, -4, 1; -4, 1, 0; 1, 0, 0] ∧
    lambdaMatrix 3 (-3) = !![-1, 3, -3, 1; 3, -3, 1, 0; -3, 1, 0, 0; 1, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- **Section 4, Example 5**: for any `n : ℕ` and `i ≤ m`,
`r_{i,m}(-n) = (-1)^i * n.choose i`. -/
theorem higherCF_neg_nat (i m n : ℕ) (hi : i ≤ m) :
    higherCF i m (-(n : ℝ)) = (-1 : ℝ) ^ i * (n.choose i : ℝ) := by
  rw [← Int.cast_natCast n, ← Int.cast_neg, higherCF_int i m (-(n : ℤ)) hi, int_multichoose_neg]
  push_cast
  rfl

/-- **Section 4, Example 6**: `-4/7 = [-1; 2, 3]`,
`Λ_2(-1) Λ_2(2) Λ_2(3) = !![-9, -4, -1; -10, -4, -1; 25, 11, 3]`,
`r_{2,2}(-4/7) = -9/25`, and `r_{1,2}(-4/7) = -2/5`. -/
theorem ex_neg_four_sevenths :
    finEvalList (-1) [2, 3] = (-4 / 7 : ℝ) ∧
    lambdaMatrix 2 (-1) * lambdaMatrix 2 2 * lambdaMatrix 2 3 =
      !![-9, -4, -1; -10, -4, -1; 25, 11, 3] ∧
    higherCF 2 2 (-4 / 7 : ℝ) = -9 / 25 ∧
    higherCF 1 2 (-4 / 7 : ℝ) = -2 / 5 := by
  have hfin : finEvalList (-1) [2, 3] = (-4 / 7 : ℝ) := by
    norm_num [finEvalList_cons, finEvalList_nil]
  have hmat : lambdaMatrix 2 (-1) * lambdaMatrix 2 2 * lambdaMatrix 2 3 =
      !![-9, -4, -1; -10, -4, -1; 25, 11, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hprod : lambdaMatrix 2 (-1) * prodLambdaMatrix 2 [2, 3] =
      !![-9, -4, -1; -10, -4, -1; 25, 11, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hr2 : higherCF 2 2 (-4 / 7 : ℝ) = -9 / 25 := by
    rw [← hfin, higherCF_finEvalList 2 2 (-1) (by simp)]
    simp only [rList_def, le_rfl, dite_true, cfVecList_def, cfMatrixList_def, hprod]
    norm_num
  have hr1 : higherCF 1 2 (-4 / 7 : ℝ) = -2 / 5 := by
    rw [← hfin, higherCF_finEvalList 1 2 (-1) (by simp)]
    simp only [rList_def, show 1 ≤ 2 by omega, dite_true, cfVecList_def, cfMatrixList_def, hprod]
    norm_num
  exact ⟨hfin, hmat, hr2, hr1⟩

/-- **Section 1, Remark 1**: for any rational `x = finEvalList a₀ l` with positive tail `l`,
`CF_m(x)` is the first column of `cfMatrixList m a₀ l` scaled by
`(cfMatrixList m a₀ l (Fin.last m) 0)⁻¹`. -/
theorem higherCFVec_eq_smul_col_zero (m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    higherCFVec m (finEvalList a₀ l) =
      (cfMatrixList m a₀ l (Fin.last m) 0)⁻¹ • fun k ↦ cfMatrixList m a₀ l k 0 := by
  ext k
  have hklt := k.isLt
  simp only [higherCFVec_def, higherCF_finEvalList (m - k.val) m a₀ hl, rList_def,
    show m - k.val ≤ m by omega, dite_true, cfVecList_def, Pi.smul_apply, smul_eq_mul]
  have hidx : (⟨m - (m - k.val), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simp; omega)
  rw [hidx, inv_mul_eq_div]

/-- **Section 1, Example 1 (vector form)**: `CF_1(x) = ![x, 1]` for all `x : ℝ`. -/
theorem higherCFVec_m_one (x : ℝ) : higherCFVec 1 x = ![x, 1] := by
  ext k
  fin_cases k
  · simp [higherCFVec_def, higherCF_m_one]
  · simp [higherCFVec_def]

/-- Iterated backward-difference operator `n ↦ (i ↦ f i (x + n) → ...)` implementing `n` steps of
`r_{i,m}(y - 1) = r_{i,m}(y) - r_{i-1,m}(y)` from `x + n` back to `x`. -/
@[expose, nolint defsWithUnderscore]
def backwardShift (f : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, y => f i y
  | n + 1, i, y =>
      let g := backwardShift f n
      if i = 0 then g 0 y else g i y - g (i - 1) y

@[simp]
theorem backwardShift_zero (f : ℕ → ℝ → ℝ) (i : ℕ) (y : ℝ) :
    backwardShift f 0 i y = f i y := rfl

theorem backwardShift_succ_zero (f : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    backwardShift f (n + 1) 0 y = backwardShift f n 0 y := rfl

theorem backwardShift_succ_of_pos (f : ℕ → ℝ → ℝ) (n : ℕ) {i : ℕ} (hi : 0 < i) (y : ℝ) :
    backwardShift f (n + 1) i y =
      backwardShift f n i y - backwardShift f n (i - 1) y := by
  simp [backwardShift, Nat.ne_of_gt hi]

private lemma backwardShift_higherCF_zero (m : ℕ) :
    ∀ (n : ℕ) (y : ℝ), backwardShift (fun j z ↦ higherCF j m z) n 0 y = 1
  | 0, y => higherCF_zero m y
  | n + 1, y => backwardShift_higherCF_zero m n y

/-- **Section 4, Proposition 1**: extending `r_{i,m}(x)` to `x < 1` via
`Λ_m(⌊x⌋)` agrees with shifting `x + n ≥ 1` and applying the backward recurrence
`r_{i,m}(y - 1) = r_{i,m}(y) - r_{i-1,m}(y)` `n` times. -/
theorem higherCF_eq_backwardShift (m : ℕ) :
    ∀ (n i : ℕ) (x : ℝ), i ≤ m →
      higherCF i m x = backwardShift (fun j y ↦ higherCF j m y) n i (x + (n : ℝ))
  | 0, i, x, _ => by simp
  | n + 1, 0, x, _ => by
      rw [higherCF_zero, backwardShift_higherCF_zero]
  | n + 1, i + 1, x, hi => by
      have ih1 := higherCF_eq_backwardShift m n (i + 1) (x + 1) hi
      have ih0 := higherCF_eq_backwardShift m n i (x + 1) (by omega)
      have hsub := higherCF_sub_one (i + 1) m (x + 1) (Nat.succ_pos i) hi
      rw [add_sub_cancel_right, Nat.add_sub_cancel] at hsub
      rw [backwardShift_succ_of_pos _ n (Nat.succ_pos i), show i.succ - 1 = i from rfl,
        Nat.cast_succ, show x + ((n : ℝ) + 1) = x + 1 + (n : ℝ) by ring, hsub, ih1, ih0]

end Examples

end Papers.arxiv_2401_12859
