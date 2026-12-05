module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Cylinders
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# $\alpha$-Continued Fraction Maximal Cylinder Parametrizations and Smoothness

Formalization of maximal cylinder parametrizations, two-branch rational boundary expansions,
cylinder displacement bounds, and $C^\infty$ regularity of Brjuno partial sums on cylinders from
Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`, `BCM.tex`):

1. **Maximal cylinder parametrization and two-branch expansion**: for all $\alpha \in (0, 1]$,
   every rational $r \in \mathbb{Q}$ admits two distinct $\alpha$-admissible blocks `(a₀ε₀, S)`
   (orientation-preserving) and `(a₀ε₀', S')` (orientation-reversing) with $S \cdot 0 = r =
   S' \cdot 0$, prefix stability on $(0, \delta)$ and $(0, \delta')$, maximal cylinder coverage
   ($\delta, \delta' \le \bar{\alpha}$), rational-$\alpha$ cylinder equality, and the cylinder
   displacement lower bound `y / (4 * q_n^2) ≤ |S · y - S · 0|`.
2. **Smoothness on cylinders**: $C^\infty$ regularity of `alphaTailAction`, `alphaBlockAction`, and
   partial sums $B_\alpha^{(K)}$ along cylinder parametrizations and on open neighborhoods inside
   cylinders for $\alpha \in \mathbb{Q} \cap (0, 1]$.

## Main declarations

- `exists_admissibleAlphaBlock_of_rat_sign_of_pos`, `exists_admissibleAlphaBlock_of_rat_sign`,
  `exists_two_admissibleAlphaBlocks_of_rat_of_pos`, `exists_two_admissibleAlphaBlocks_of_rat`,
  `exists_two_admissibleAlphaBlocks_of_rat_eq_image_of_pos`,
  `exists_two_admissibleAlphaBlocks_of_rat_eq_image`, `abs_alphaBlockAction_sub_zero_ge_of_pos`,
  `abs_alphaBlockAction_sub_zero_ge`, `not_lemma_2_2_open_eq_explicit`,
  `not_lemma_2_2_open_eq_at_half`, `not_lemma_2_2_nonempty_tail_at_zero_of_pos`,
  `not_lemma_2_2_nonempty_tail_at_zero`.
- `contDiffOn_alphaTailAction`, `contDiffOn_alphaBlockAction`,
  `contDiffOn_brjunoPartialSum_alphaBlockAction`, `contDiffOn_brjunoPartialSum_rat_cylinder_of_pos`,
  `contDiffOn_brjunoPartialSum_rat_cylinder`,
  `exists_open_contDiffOn_brjunoPartialSum_alphaCylinder`.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 2 (Lemma 2.2 `\label{cilindri}`, `BCM.tex:462-477`):
  `exists_admissibleAlphaBlock_of_rat_sign_of_pos`, `exists_admissibleAlphaBlock_of_rat_sign`,
  `exists_two_admissibleAlphaBlocks_of_rat_of_pos`, `exists_two_admissibleAlphaBlocks_of_rat`,
  `exists_two_admissibleAlphaBlocks_of_rat_eq_image_of_pos`,
  `exists_two_admissibleAlphaBlocks_of_rat_eq_image`, and boundary/tail counterexamples
  `not_lemma_2_2_open_eq_explicit`, `not_lemma_2_2_open_eq_at_half`,
  `not_lemma_2_2_nonempty_tail_at_zero_of_pos`, `not_lemma_2_2_nonempty_tail_at_zero`.
- Section 2.1 (`\eqref{y}`, `BCM.tex:494-500`): `abs_alphaBlockAction_sub_zero_ge_of_pos`,
  `abs_alphaBlockAction_sub_zero_ge`.
- Section 3.1 (Lemma 3.1, `BCM.tex:524-526`): `contDiffOn_brjunoPartialSum_rat_cylinder_of_pos`,
  `contDiffOn_brjunoPartialSum_rat_cylinder`,
  `exists_open_contDiffOn_brjunoPartialSum_alphaCylinder`.

## Implementation notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

Lemma 2.2 (`\label{cilindri}`, `BCM.tex:462-477`) states that for all $\alpha \in (0, 1)$ and
$r \in \mathbb{Q}$, there exist blocks $S, S' \in \mathcal{L}$ (with tail length $n \ge 1$ per
`BCM.tex:430-443`) and $\delta, \delta' > 0$ such that $I_S = \{S \cdot y,\, 0 < y < \delta\}$
and $I_{S'} = \{S' \cdot y,\, 0 < y < \delta'\}$. Three boundary points require care:
1. Cylinders $I_S$ contain only irrational points (`∩ {x | Irrational x}`).
2. When $\alpha$ is irrational (e.g., $\alpha = (\sqrt{2})^{-1}$ at $r = 1/2$), the cylinder
   $I_S$ can contain its irrational endpoint $S \cdot \delta$ (`x = (1 + α)⁻¹` for
   `((0, 1); [(2, -1)])`), refuting open-interval equality (`not_lemma_2_2_open_eq_explicit`,
   `not_lemma_2_2_open_eq_at_half`) and yielding `Ioo 0 δ ⊆ cyl ⊆ Ioc 0 δ`
   (`exists_two_admissibleAlphaBlocks_of_rat_of_pos`, `exists_two_admissibleAlphaBlocks_of_rat`),
   with exact `Ioo 0 δ` equality restored for rational $\alpha \in \mathbb{Q} \cap (0, 1]$
   (`exists_two_admissibleAlphaBlocks_of_rat_eq_image_of_pos`,
   `exists_two_admissibleAlphaBlocks_of_rat_eq_image`).
3. At integer $r \in \mathbb{Z}$ (e.g., $r = 0$), right-branch expansions must allow empty tail
   `S = []` (`not_lemma_2_2_nonempty_tail_at_zero_of_pos`, `not_lemma_2_2_nonempty_tail_at_zero`),
   matching the `r.den ≠ 1 → 1 ≤ S.length` guard.
-/

public section

open Filter Finset Set Topology

namespace Papers.arxiv_2401_17679

/-! ### Maximal Cylinder Parametrization, Two-Branch Expansion, and Distance Bound -/

section MaximalCylinders

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma continuousAt_alphaTailAction :
    ∀ {T : List (ℤ × ℤ)} {y₀ : ℝ}, AlphaTailNonzero T y₀ → ContinuousAt (alphaTailAction T) y₀
  | [], _, _ => by
    rw [show alphaTailAction [] = id from funext alphaTailAction_nil]; exact continuousAt_id
  | (a, ε) :: rest, y₀, h => by
    rcases (alphaTailNonzero_cons a ε rest y₀).mp h with ⟨h0, hrest⟩
    rw [show alphaTailAction ((a, ε) :: rest) =
      fun y : ℝ ↦ ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ from
      funext fun y ↦ alphaTailAction_cons a ε rest y]
    exact (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_alphaTailAction hrest))).inv₀ h0

private lemma eventually_alphaTailNonzero :
    ∀ {T : List (ℤ × ℤ)} {y₀ : ℝ}, AlphaTailNonzero T y₀ →
      ∀ᶠ y in nhds y₀, AlphaTailNonzero T y
  | [], _, _ => Filter.Eventually.of_forall fun _ ↦ alphaTailNonzero_nil _
  | (a, ε) :: rest, y₀, h => by
    rcases (alphaTailNonzero_cons a ε rest y₀).mp h with ⟨h0, hrest⟩
    have hc : ContinuousAt (fun y : ℝ ↦ (a : ℝ) + (ε : ℝ) * alphaTailAction rest y) y₀ :=
      continuousAt_const.add (continuousAt_const.mul (continuousAt_alphaTailAction hrest))
    filter_upwards [hc.eventually_ne h0, eventually_alphaTailNonzero hrest] with y hy0 hyrest
    exact (alphaTailNonzero_cons a ε rest y).mpr ⟨hy0, hyrest⟩

private lemma step_weak_brackets {α x : ℝ} {j : ℕ} (hne : alphaOrbit α x j ≠ 0)
    {a ε : ℤ} {y : ℝ} (ha : alphaDigit α x (j + 1) = a) (hε : alphaSign α x (j + 1) = ε)
    (hy : alphaOrbit α x (j + 1) = y) : α - 1 ≤ (ε : ℝ) * y ∧ (ε : ℝ) * y < α := by
  have hlo : (a : ℝ) ≤ (alphaOrbit α x j)⁻¹ - α + 1 := by
    rw [← ha]; simp only [alphaDigit_succ, hne, ↓reduceIte]; exact Int.floor_le _
  have hhi : (alphaOrbit α x j)⁻¹ - α + 1 < (a : ℝ) + 1 := by
    rw [← ha]; simp only [alphaDigit_succ, hne, ↓reduceIte]; exact Int.lt_floor_add_one _
  have hinv := inv_alphaOrbit_eq_digit_add_sign_mul hne
  rw [ha, hε, hy] at hinv; rw [hinv] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma alphaPrefix_of_open_brackets {α : ℝ} {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {y : ℝ}
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (hypos : ∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) y)
    (h0_btwn : alphaBar α - 1 < (a₀ε₀.2 : ℝ) * alphaTailAction S y ∧
      (a₀ε₀.2 : ℝ) * alphaTailAction S y < alphaBar α)
    (hj_btwn : ∀ (j : ℕ) (hj : j < S.length),
      α - 1 < ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y ∧
      ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y < α) :
    BlockPrefixProps α a₀ε₀ S y := by
  set x : ℝ := alphaBlockAction a₀ε₀ S y
  have hx_def : x = (a₀ε₀.1 : ℝ) + (a₀ε₀.2 : ℝ) * alphaTailAction S y :=
    alphaBlockAction_def a₀ε₀ S y
  have hy0 : 0 < alphaTailAction S y := by simpa using hypos 0 (Nat.zero_le _)
  have hdig0 : alphaDigit α x 0 = a₀ε₀.1 := by
    rw [alphaDigit_zero, hx_def]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hsig0 : alphaSign α x 0 = a₀ε₀.2 := by
    rw [alphaSign_zero, hdig0, hx_def]; rcases hε₀ with h1 | h1 <;> rw [h1]
    exacts [ite_eq_left_iff.mpr fun h ↦ absurd (by push_cast; linarith) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by push_cast; linarith)]
  have horb0 : alphaOrbit α x 0 = alphaTailAction S y := by
    rw [alphaOrbit_zero, alphaMod_def, ← alphaDigit_zero α x, hdig0, hx_def]
    rcases hε₀ with h1 | h1 <;> rw [h1]
    · rw [abs_of_pos (by push_cast; linarith)]; push_cast; ring
    · rw [abs_of_neg (by push_cast; linarith)]; push_cast; ring
  have hstep : ∀ (j : ℕ) (hj : j < S.length),
      alphaOrbit α x j = alphaTailAction (S.drop j) y →
      (alphaDigit α x (j + 1), alphaSign α x (j + 1)) = S[j] := fun j hj horb_j ↦ by
    have hj_ne : alphaOrbit α x j ≠ 0 := by rw [horb_j]; exact (hypos j hj.le).ne'
    have hinv_eq : (alphaOrbit α x j)⁻¹ =
        ((S[j]).1 : ℝ) + ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y := by
      rw [horb_j, ← List.cons_getElem_drop_succ (h := hj), alphaTailAction_cons, inv_inv]
    obtain ⟨hjlo, hjhi⟩ := hj_btwn j hj; have hy_next := hypos (j + 1) hj
    have hdig : alphaDigit α x (j + 1) = (S[j]).1 := by
      simp only [alphaDigit_succ, hj_ne, ↓reduceIte, hinv_eq]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hsig : alphaSign α x (j + 1) = (S[j]).2 := by
      simp only [alphaSign_succ, hj_ne, ↓reduceIte, hdig, hinv_eq]
      rcases hS S[j] (List.getElem_mem hj) with hs1 | hs1 <;> rw [hs1]
      exacts [ite_eq_left_iff.mpr fun h ↦ absurd (by push_cast; linarith) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by push_cast; linarith)]
    exact Prod.ext hdig hsig
  have horb_all : ∀ j ≤ S.length, alphaOrbit α x j = alphaTailAction (S.drop j) y := fun j ↦ by
    induction j with
    | zero => intro _; simpa using horb0
    | succ k ih =>
      intro hk; have hk_lt := Nat.lt_of_succ_le hk; have horb_k := ih hk_lt.le
      have hk_ne : alphaOrbit α x k ≠ 0 := by rw [horb_k]; exact (hypos k hk_lt.le).ne'
      have hps := Prod.ext_iff.mp (hstep k hk_lt horb_k); dsimp only at hps
      have hinv := inv_alphaOrbit_eq_digit_add_sign_mul hk_ne
      rw [hps.1, hps.2, horb_k, ← List.cons_getElem_drop_succ (h := hk_lt), alphaTailAction_cons,
        inv_inv] at hinv
      have hs_ne : ((S[k]).2 : ℝ) ≠ 0 := by
        rcases hS S[k] (List.getElem_mem hk_lt) with hs1 | hs1 <;> simp [hs1]
      exact mul_left_cancel₀ hs_ne (by linarith)
  rw [blockPrefixProps_iff]
  refine ⟨Prod.ext hdig0 hsig0, List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_,
    by simpa [List.drop_length] using horb_all S.length le_rfl,
    fun j hj ↦ ⟨horb_all j hj, hypos j hj⟩⟩
  rw [alphaPrefix_getElem _ _ _ hj₁]; exact hstep j hj₂ (horb_all j hj₂.le)

private lemma cylinder_weak_brackets {α : ℝ} {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {x : ℝ}
    (hx : x ∈ alphaCylinder α a₀ε₀ S) :
    (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
    let y₀ := alphaOrbit α x S.length
    x = alphaBlockAction a₀ε₀ S y₀ ∧ AlphaTailNonzero S y₀ ∧
    (∀ j ≤ S.length, alphaOrbit α x j = alphaTailAction (S.drop j) y₀ ∧
      0 < alphaTailAction (S.drop j) y₀) ∧
    (alphaBar α - 1 ≤ (a₀ε₀.2 : ℝ) * alphaTailAction S y₀ ∧
      (a₀ε₀.2 : ℝ) * alphaTailAction S y₀ < alphaBar α) ∧
    (∀ (j : ℕ) (hj : j < S.length),
      α - 1 ≤ ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y₀ ∧
      ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y₀ < α) := by
  rw [mem_alphaCylinder_iff] at hx
  rcases hx with ⟨hx_irr, h0, hpref⟩
  have hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hgj := alphaPrefix_getElem α x S.length (by simpa [hpref] using hj)
    simp only [hpref] at hgj; rw [hgj]; exact alphaSign_eq_one_or_neg_one α x (j + 1)
  obtain ⟨horb_eq, hy₀_nz, hx_eq⟩ := eq_alphaBlockAction_of_orbit_ne_zero α x (n := S.length)
    fun k _ ↦ (irrational_alphaOrbit hx_irr k).ne_zero
  rw [hpref] at horb_eq hy₀_nz hx_eq; rw [h0] at hx_eq
  refine ⟨(Prod.ext_iff.mp h0).2 ▸ alphaSign_eq_one_or_neg_one α x 0, hS, hx_eq, hy₀_nz,
    fun j hj ↦ ⟨horb_eq j hj, horb_eq j hj ▸ alphaOrbit_pos_of_irrational (α := α) hx_irr j⟩,
    ?_, fun j hj ↦ ?_⟩
  · have hlo := Int.floor_le (x - alphaBar α + 1)
    have hhi := Int.lt_floor_add_one (x - alphaBar α + 1)
    have h0p := Prod.ext_iff.mp h0; dsimp only at h0p
    rw [← alphaDigit_zero, h0p.1, hx_eq, alphaBlockAction_def] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · have hget : S[j] = (alphaDigit α x (j + 1), alphaSign α x (j + 1)) := by
      simpa [hpref] using alphaPrefix_getElem α x S.length (by simpa [hpref] using hj)
    exact step_weak_brackets (irrational_alphaOrbit (α := α) hx_irr j).ne_zero
      (Prod.ext_iff.mp hget).1.symm (Prod.ext_iff.mp hget).2.symm
      (horb_eq (j + 1) (Nat.succ_le_of_lt hj))

private lemma exists_open_prefix_nhds_of_rat_cylinder (q : ℚ)
    {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {x : ℝ}
    (hx : x ∈ alphaCylinder (q : ℝ) a₀ε₀ S) :
    (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
    let y₀ := alphaOrbit (q : ℝ) x S.length
    x = alphaBlockAction a₀ε₀ S y₀ ∧ AlphaTailNonzero S y₀ ∧
    ∃ W : Set ℝ, IsOpen W ∧ y₀ ∈ W ∧ W ⊆ Ioo 0 (alphaBar (q : ℝ)) ∧
      ∀ y ∈ W, AlphaTailNonzero S y ∧ BlockPrefixProps (q : ℝ) a₀ε₀ S y := by
  set α : ℝ := (q : ℝ)
  have hx_mem := (mem_alphaCylinder_iff α a₀ε₀ S x).mp hx
  have hx_irr := hx_mem.1
  obtain ⟨hε₀, hS_signs, hx_eq, hy₀_nz, horb_eq, h0_bd, hj_bd⟩ := cylinder_weak_brackets hx
  set y₀ : ℝ := alphaOrbit α x S.length
  have hy₀_mem : y₀ ∈ Ioo 0 (alphaBar α) :=
    ⟨alphaOrbit_pos_of_irrational (α := α) hx_irr S.length,
      alphaOrbit_lt_alphaBar_of_rat_irrational q hx_irr S.length⟩
  have h0_open : alphaBar α - 1 < (a₀ε₀.2 : ℝ) * alphaTailAction S y₀ ∧
      (a₀ε₀.2 : ℝ) * alphaTailAction S y₀ < alphaBar α := ⟨lt_of_le_of_ne h0_bd.1 fun heq ↦ by
    have hirr0 : Irrational (x - alphaBar α + 1) := by
      rcases le_total α (1 / 2) with hle | hge
      · rw [alphaBar_of_le_half hle]
        exact fun ⟨t, ht⟩ ↦ hx_irr ⟨t - q, by push_cast [α]; linarith⟩
      · rw [alphaBar_of_ge_half hge]
        exact fun ⟨t, ht⟩ ↦ hx_irr ⟨t + q - 1, by push_cast [α]; linarith⟩
    exact hirr0.ne_int a₀ε₀.1 (by rw [hx_eq, alphaBlockAction_def, ← heq]; ring), h0_bd.2⟩
  have hj_open : ∀ (j : ℕ) (hj : j < S.length),
      α - 1 < ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y₀ ∧
      ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y₀ < α := fun j hj ↦
    ⟨lt_of_le_of_ne (hj_bd j hj).1 fun heq ↦ by
      have hirr_j := irrational_alphaOrbit (α := α) hx_irr j
      have hirr_inv : Irrational ((alphaOrbit α x j)⁻¹ - α + 1) := fun ⟨t, ht⟩ ↦
        hirr_j.inv ⟨t + q - 1, by push_cast [α]; linarith⟩
      have hget : S[j] = (alphaDigit α x (j + 1), alphaSign α x (j + 1)) := by
        simpa [hx_mem.2.2] using alphaPrefix_getElem α x S.length (by simpa [hx_mem.2.2] using hj)
      have hgetp := Prod.ext_iff.mp hget; dsimp only at hgetp
      have hinv := inv_alphaOrbit_eq_digit_add_sign_mul hirr_j.ne_zero
      rw [← hgetp.1, ← hgetp.2, (horb_eq (j + 1) (Nat.succ_le_of_lt hj)).1] at hinv
      exact hirr_inv.ne_int (S[j]).1 (by rw [hinv, ← heq]; ring), (hj_bd j hj).2⟩
  have h_ev : ∀ᶠ y in nhds y₀, y ∈ Ioo 0 (alphaBar α) ∧ AlphaTailNonzero S y ∧
      (∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) y) ∧
      (alphaBar α - 1 < (a₀ε₀.2 : ℝ) * alphaTailAction S y ∧
        (a₀ε₀.2 : ℝ) * alphaTailAction S y < alphaBar α) ∧
      (∀ (j : ℕ) (hj : j < S.length),
        α - 1 < ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y ∧
        ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y < α) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy₀_mem, eventually_alphaTailNonzero hy₀_nz,
      Filter.eventually_all.mpr fun j : Fin (S.length + 1) ↦
        (continuousAt_alphaTailAction (alphaTailNonzero_drop hy₀_nz j)).eventually
          (Ioi_mem_nhds (horb_eq j (Nat.le_of_lt_succ j.isLt)).2),
      ((continuousAt_const.mul (continuousAt_alphaTailAction hy₀_nz)).tendsto).eventually
        (Ioo_mem_nhds h0_open.1 h0_open.2),
      Filter.eventually_all.mpr fun j : Fin S.length ↦
        ((continuousAt_const.mul (continuousAt_alphaTailAction
          (alphaTailNonzero_drop hy₀_nz (j + 1)))).tendsto).eventually
          (Ioo_mem_nhds (hj_open j j.isLt).1 (hj_open j j.isLt).2)]
      with y hyIoo hynz hypos hy0 hyj
    exact ⟨hyIoo, hynz, fun j hj ↦ hypos ⟨j, Nat.lt_succ_of_le hj⟩, hy0, fun j hj ↦ hyj ⟨j, hj⟩⟩
  obtain ⟨W, hW_sub, hW_open, hy₀W⟩ := mem_nhds_iff.mp h_ev
  refine ⟨hε₀, hS_signs, hx_eq, hy₀_nz, W, hW_open, hy₀W, fun y hyW ↦ (hW_sub hyW).1, ?_⟩
  intro y hyW; obtain ⟨_, hynz, hypos, hy0, hyj⟩ := hW_sub hyW
  exact ⟨hynz, alphaPrefix_of_open_brackets hε₀ hS_signs hypos hy0 hyj⟩

private lemma alphaTailAction_mono_extend {δ₀ y₂ : ℝ} (hδ₀ : 0 < δ₀) (hy₂ : 0 < y₂) :
    ∀ T : List (ℤ × ℤ),
      (∀ p ∈ T, p.2 = 1 ∨ p.2 = -1) → AlphaTailNonzero T 0 → AlphaTailNonzero T y₂ →
      (∀ j ≤ T.length,
        (∀ y ∈ Ioo 0 δ₀, 0 < alphaTailAction (T.drop j) y) ∧ 0 < alphaTailAction (T.drop j) y₂) →
      ContinuousOn (alphaTailAction T) (Icc 0 y₂) ∧
      (StrictMonoOn (alphaTailAction T) (Icc 0 y₂) ∨
        StrictAntiOn (alphaTailAction T) (Icc 0 y₂)) ∧
      (∀ y ∈ Icc 0 y₂, AlphaTailNonzero T y) ∧ (∀ y ∈ Ioo 0 y₂, 0 < alphaTailAction T y)
  | [], _, _, _, _ => by
    rw [show alphaTailAction [] = id from funext alphaTailAction_nil]
    exact ⟨continuousOn_id, Or.inl strictMonoOn_id,
      fun _ _ ↦ alphaTailNonzero_nil _, fun _ hy ↦ hy.1⟩
  | (a, ε) :: rest, hT_signs, hnz0, hnz2, hpos_d => by
    rcases (alphaTailNonzero_cons a ε rest 0).mp hnz0 with ⟨hd0_ne, hnz0_r⟩
    rcases (alphaTailNonzero_cons a ε rest y₂).mp hnz2 with ⟨hd2_ne, hnz2_r⟩
    obtain ⟨hcont_r, hmono_r, hnz_r, _⟩ := alphaTailAction_mono_extend hδ₀ hy₂ rest
      (fun q hq ↦ hT_signs q (List.mem_cons_of_mem _ hq)) hnz0_r hnz2_r
      fun j hj ↦ by simpa using hpos_d (j + 1) (Nat.succ_le_succ hj)
    set d : ℝ → ℝ := fun y ↦ (a : ℝ) + (ε : ℝ) * alphaTailAction rest y
    have hcont_d : ContinuousOn d (Icc 0 y₂) :=
      continuousOn_const.add (continuousOn_const.mul hcont_r)
    have hmono_d : StrictMonoOn d (Icc 0 y₂) ∨ StrictAntiOn d (Icc 0 y₂) := by
      rcases (by simpa using hT_signs (a, ε) List.mem_cons_self : ε = 1 ∨ ε = -1) with hε | hε <;>
        rcases hmono_r with hm | hm <;> [left; right; right; left] <;>
        exact fun x hx y hy hxy ↦ by dsimp only [d]; rw [hε]; push_cast; linarith [hm hx hy hxy]
    have hd0_pos : 0 < d 0 := by
      have htd := (hcont_d 0 ⟨le_rfl, hy₂.le⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hy₂) Ioo_subset_Icc_self))
      have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ d y := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hy₂)] with y hy
        have hp := (hpos_d 0 (Nat.zero_le _)).1 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
        simp only [List.drop_zero, alphaTailAction_cons] at hp; exact (inv_pos.mp hp).le
      exact lt_of_le_of_ne (ge_of_tendsto htd hev) (Ne.symm hd0_ne)
    have hd2_pos : 0 < d y₂ := by
      have hp := (hpos_d 0 (Nat.zero_le _)).2
      simp only [List.drop_zero, alphaTailAction_cons] at hp; exact inv_pos.mp hp
    have hd_pos : ∀ y ∈ Icc 0 y₂, 0 < d y := fun y hy ↦ by
      rcases hmono_d with hm | hm
      · exact (eq_or_lt_of_le hy.1).elim (· ▸ hd0_pos) (hd0_pos.trans <| hm ⟨le_rfl, hy₂.le⟩ hy ·)
      · exact (eq_or_lt_of_le hy.2).elim (· ▸ hd2_pos) (hd2_pos.trans <| hm hy ⟨hy₂.le, le_rfl⟩ ·)
    have heq : alphaTailAction ((a, ε) :: rest) = fun y ↦ (d y)⁻¹ :=
      funext fun y ↦ alphaTailAction_cons a ε rest y
    refine ⟨by rw [heq]; exact hcont_d.inv₀ fun y hy ↦ (hd_pos y hy).ne',
      hmono_d.elim (fun hm ↦ Or.inr fun x hx y hy hxy ↦
          heq ▸ inv_strictAnti₀ (hd_pos x hx) (hm hx hy hxy))
        (fun hm ↦ Or.inl fun x hx y hy hxy ↦
          heq ▸ inv_strictAnti₀ (hd_pos y hy) (hm hx hy hxy)),
      fun y hy ↦ (alphaTailNonzero_cons a ε rest y).mpr ⟨(hd_pos y hy).ne', hnz_r y hy⟩,
      fun y hy ↦ by rw [alphaTailAction_cons]; exact inv_pos.mpr (hd_pos y ⟨hy.1.le, hy.2.le⟩)⟩

private lemma strict_btwn_of_mono_or_anti {δ₀ y₂ L U : ℝ} (hδ₀ : 0 < δ₀) (hy₂ : 0 < y₂)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc 0 y₂))
    (hmono : StrictMonoOn f (Icc 0 y₂) ∨ StrictAntiOn f (Icc 0 y₂)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hz : ∀ z ∈ Ioo 0 δ₀, L ≤ (ε : ℝ) * f z ∧ (ε : ℝ) * f z < U)
    (h2 : L ≤ (ε : ℝ) * f y₂ ∧ (ε : ℝ) * f y₂ ≤ U) {y : ℝ} (hy : y ∈ Ioo 0 y₂) :
    L < (ε : ℝ) * f y ∧ (ε : ℝ) * f y < U := by
  have htd := ((continuousWithinAt_const (b := (ε : ℝ))).mul
    (hcont 0 ⟨le_rfl, hy₂.le⟩)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hy₂) Ioo_subset_Icc_self))
  have hmem : Ioo 0 (min δ₀ y₂) ∈ nhdsWithin (0 : ℝ) (Ioi 0) := Ioo_mem_nhdsGT (lt_min hδ₀ hy₂)
  have h0_lo : L ≤ (ε : ℝ) * f 0 := ge_of_tendsto htd
    (mem_of_superset hmem fun z hz' ↦ (hz z ⟨hz'.1, hz'.2.trans_le (min_le_left _ _)⟩).1)
  have h0_hi : (ε : ℝ) * f 0 ≤ U := le_of_tendsto htd
    (mem_of_superset hmem fun z hz' ↦ (hz z ⟨hz'.1, hz'.2.trans_le (min_le_left _ _)⟩).2.le)
  rcases hmono with hm | hm <;>
    have hlt0 := hm ⟨le_rfl, hy₂.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1 <;>
    have hlt2 := hm ⟨hy.1.le, hy.2.le⟩ ⟨hy₂.le, le_rfl⟩ hy.2 <;>
    rcases hε with rfl | rfl <;> push_cast at * <;> exact ⟨by linarith, by linarith⟩

private lemma alphaBlockAction_convex_prefix {α : ℝ} {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1)
    (hS_signs : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (h_pref0 : ∀ y ∈ Ioo 0 δ₀, BlockPrefixProps α a₀ε₀ S y)
    (h_nz0 : AlphaTailNonzero S 0) {x₂ : ℝ} (hx₂ : x₂ ∈ alphaCylinder α a₀ε₀ S) :
    ∀ y ∈ Ioo 0 (alphaOrbit α x₂ S.length),
      AlphaTailNonzero S y ∧ BlockPrefixProps α a₀ε₀ S y := by
  obtain ⟨_, _, _, hy₂_nz, h2_orb, h2_0bd, h2_jbd⟩ := cylinder_weak_brackets hx₂
  have hx₂_irr : Irrational x₂ := ((mem_alphaCylinder_iff α a₀ε₀ S x₂).mp hx₂).1
  set y₂ : ℝ := alphaOrbit α x₂ S.length
  have hy₂_pos : 0 < y₂ := alphaOrbit_pos_of_irrational (α := α) hx₂_irr S.length
  have h_ext : ∀ j ≤ S.length, ContinuousOn (alphaTailAction (S.drop j)) (Icc 0 y₂) ∧
      (StrictMonoOn (alphaTailAction (S.drop j)) (Icc 0 y₂) ∨
        StrictAntiOn (alphaTailAction (S.drop j)) (Icc 0 y₂)) ∧
      (∀ y ∈ Icc 0 y₂, AlphaTailNonzero (S.drop j) y) ∧
      (∀ y ∈ Ioo 0 y₂, 0 < alphaTailAction (S.drop j) y) := fun j hj ↦ by
    refine alphaTailAction_mono_extend hδ₀ hy₂_pos (S.drop j)
      (fun p hp ↦ hS_signs p (List.mem_of_mem_drop hp))
      (alphaTailNonzero_drop h_nz0 j) (alphaTailNonzero_drop hy₂_nz j) fun k hk ↦ ?_
    rw [List.drop_drop]; have hjk : j + k ≤ S.length := by rw [List.length_drop] at hk; omega
    exact ⟨fun y hy ↦ (((blockPrefixProps_iff _ _ _ _).mp (h_pref0 y hy)).2.2.2 (j + k) hjk).2,
      (h2_orb (j + k) hjk).2⟩
  intro y hy
  have hypos : ∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) y :=
    fun j hj ↦ (h_ext j hj).2.2.2 y hy
  have h0_btwn : alphaBar α - 1 < (a₀ε₀.2 : ℝ) * alphaTailAction S y ∧
      (a₀ε₀.2 : ℝ) * alphaTailAction S y < alphaBar α := by
    refine strict_btwn_of_mono_or_anti hδ₀ hy₂_pos (by simpa using (h_ext 0 (Nat.zero_le _)).1)
      (by simpa using (h_ext 0 (Nat.zero_le _)).2.1) hε₀ (fun z hz ↦ ?_)
      ⟨h2_0bd.1, h2_0bd.2.le⟩ hy
    have hlo := Int.floor_le (alphaBlockAction a₀ε₀ S z - alphaBar α + 1)
    have hhi := Int.lt_floor_add_one (alphaBlockAction a₀ε₀ S z - alphaBar α + 1)
    have hp0 := Prod.ext_iff.mp ((blockPrefixProps_iff _ _ _ _).mp (h_pref0 z hz)).1
    dsimp only at hp0
    rw [← alphaDigit_zero, hp0.1, alphaBlockAction_def] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hj_btwn : ∀ (j : ℕ) (hj : j < S.length),
      α - 1 < ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y ∧
      ((S[j]).2 : ℝ) * alphaTailAction (S.drop (j + 1)) y < α := fun j hj ↦ by
    refine strict_btwn_of_mono_or_anti hδ₀ hy₂_pos (h_ext (j + 1) (Nat.succ_le_of_lt hj)).1
      (h_ext (j + 1) (Nat.succ_le_of_lt hj)).2.1 (hS_signs S[j] (List.getElem_mem hj))
      (fun z hz ↦ ?_) ⟨(h2_jbd j hj).1, (h2_jbd j hj).2.le⟩ hy
    have hpz := (blockPrefixProps_iff _ _ _ _).mp (h_pref0 z hz)
    have hget : S[j] = (alphaDigit α (alphaBlockAction a₀ε₀ S z) (j + 1),
        alphaSign α (alphaBlockAction a₀ε₀ S z) (j + 1)) := by
      simpa [hpz.2.1] using
        alphaPrefix_getElem α (alphaBlockAction a₀ε₀ S z) S.length (by simpa [hpz.2.1] using hj)
    exact step_weak_brackets (by rw [(hpz.2.2.2 j hj.le).1]; exact (hpz.2.2.2 j hj.le).2.ne')
      (Prod.ext_iff.mp hget).1.symm (Prod.ext_iff.mp hget).2.symm
      (hpz.2.2.2 (j + 1) (Nat.succ_le_of_lt hj)).1
  exact ⟨by simpa using (h_ext 0 (Nat.zero_le _)).2.2.1 y ⟨hy.1.le, hy.2.le⟩,
    alphaPrefix_of_open_brackets hε₀ hS_signs hypos h0_btwn hj_btwn⟩

private lemma rat_germ_block_of_pos_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ δ ≤ alphaBar α ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧
      (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ, BlockPrefixProps α a₀ε₀ S y) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ (r.den ≠ 1 → 1 ≤ S.length) := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · obtain ⟨a₀ε₀, S, δ, hδ, hδ1, rest⟩ := rat_germ_block (by norm_num) le_rfl r hs
    exact ⟨a₀ε₀, S, δ, hδ, by simpa using hδ1, rest⟩
  · exact rat_germ_block_of_pos hα0 hlt r hs

private lemma exists_rat_block_maximal_of_sign {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ η : ℝ),
      0 < δ ∧ δ ≤ alphaBar α ∧ 0 < η ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧
      (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ IsAdmissibleAlphaBlock α a₀ε₀ S ∧
      (if s = 1 then StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)
        else StrictAntiOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧ (∀ y ∈ Ioo 0 δ, BlockPrefixProps α a₀ε₀ S y) ∧
      (if s = 1 then alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)
        else alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo ((r : ℝ) - η) (r : ℝ)) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) ∧
      (alphaCylinder α a₀ε₀ S ⊆ (alphaBlockAction a₀ε₀ S '' Ioc 0 δ) ∩ {x | Irrational x}) ∧
      (r.den ≠ 1 → 1 ≤ S.length) ∧
      (∀ q : ℚ, (q : ℝ) = α →
        alphaCylinder α a₀ε₀ S = (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x}) := by
  obtain ⟨a₀ε₀, S, δ₀, hδ₀, hδ₀_bar, hε₀, hS_signs, hdet, h0, hnz0, hpref0, hadm, hnonint⟩ :=
    rat_germ_block_of_pos_le hα0 hα1 r hs
  set Y : Set ℝ :=
    {y : ℝ | y ∈ Ioc 0 (alphaBar α) ∧ ∃ x ∈ alphaCylinder α a₀ε₀ S, alphaOrbit α x S.length = y}
  have hY_sub : ∀ y ∈ Ioo 0 δ₀, Irrational y → y ∈ Y := fun y hy hy_irr ↦ by
    have hp := (blockPrefixProps_iff _ _ _ _).mp (hpref0 y hy)
    exact ⟨⟨hy.1, hy.2.le.trans hδ₀_bar⟩, alphaBlockAction a₀ε₀ S y,
      (mem_alphaCylinder_iff α a₀ε₀ S _).mpr
        ⟨(irrational_alphaBlockAction_iff hε₀ hS_signs (hnz0 y ⟨hy.1.le, hy.2⟩)).mpr hy_irr,
          hp.1, hp.2.1⟩, hp.2.2.1⟩
  have hY_ne : Y.Nonempty := by
    obtain ⟨y₁, hy₁_irr, hy₁_pos, hy₁_lt⟩ := exists_irrational_btwn hδ₀
    exact ⟨y₁, hY_sub y₁ ⟨hy₁_pos, hy₁_lt⟩ hy₁_irr⟩
  have hY_bdd : BddAbove Y := ⟨alphaBar α, fun _ hy ↦ hy.1.2⟩; set δ : ℝ := sSup Y
  have hδ₀_le : δ₀ ≤ δ := le_of_forall_lt fun c hc ↦ by
    obtain ⟨y₁, hy₁_irr, hy₁_lo, hy₁_hi⟩ := exists_irrational_btwn (max_lt hδ₀ hc)
    exact (lt_of_le_of_lt (le_max_right 0 c) hy₁_lo).trans_le
      (le_csSup hY_bdd (hY_sub y₁ ⟨lt_of_le_of_lt (le_max_left 0 c) hy₁_lo, hy₁_hi⟩ hy₁_irr))
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀ hδ₀_le
  have hδ_le_bar : δ ≤ alphaBar α := csSup_le hY_ne fun _ hy ↦ hy.1.2
  have h_pref_Ioo : ∀ y ∈ Ioo 0 δ, AlphaTailNonzero S y ∧ BlockPrefixProps α a₀ε₀ S y :=
    fun y hy ↦ by
      obtain ⟨y₂, ⟨_, x₂, hx₂, rfl⟩, hy_lt2⟩ := exists_lt_of_lt_csSup hY_ne hy.2
      exact alphaBlockAction_convex_prefix hδ₀ hε₀ hS_signs hpref0 (hnz0 0 ⟨le_rfl, hδ₀⟩) hx₂ y
        ⟨hy.1, hy_lt2⟩
  have h_nz_Ico : ∀ y ∈ Ico 0 δ, AlphaTailNonzero S y := fun y hy ↦
    (eq_or_lt_of_le hy.1).elim (· ▸ hnz0 0 ⟨le_rfl, hδ₀⟩) (fun hy0 ↦ (h_pref_Ioo y ⟨hy0, hy.2⟩).1)
  have h_den_pos_Icc := blockCoeffs_den_pos_of_pref_of_pos hα0 hα1 hδ₀
    (hδ_le_bar.trans (alphaBar_le_one hα0.le hα1)) hε₀ hS_signs
    (fun y hy ↦ hnz0 y ⟨hy.1.le, hy.2⟩) hpref0
  obtain ⟨h_mono_anti, η, hη_pos, h_img⟩ :=
    blockAction_interval_props hs hδ_pos hdet h0 h_nz_Ico h_den_pos_Icc
  have h_sub_cyl : (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆
      alphaCylinder α a₀ε₀ S := by
    rintro _ ⟨⟨y, hy, rfl⟩, hx_irr⟩
    have hp := (blockPrefixProps_iff _ _ _ _).mp (h_pref_Ioo y hy).2
    exact (mem_alphaCylinder_iff α a₀ε₀ S _).mpr ⟨hx_irr, hp.1, hp.2.1⟩
  have h_sup_cyl : alphaCylinder α a₀ε₀ S ⊆
      (alphaBlockAction a₀ε₀ S '' Ioc 0 δ) ∩ {x | Irrational x} := fun x hx ↦ by
    have hx' := (mem_alphaCylinder_iff α a₀ε₀ S x).mp hx
    have hx_irr := hx'.1; set y := alphaOrbit α x S.length
    have hy_pos := alphaOrbit_pos_of_irrational (α := α) hx_irr S.length
    have hy_le : y ≤ alphaBar α := alphaOrbit_le_alphaBar α x S.length
    obtain ⟨_, _, hx_eq⟩ := eq_alphaBlockAction_of_orbit_ne_zero α x (n := S.length)
      fun k _ ↦ (irrational_alphaOrbit hx_irr k).ne_zero
    rw [hx'.2.1, hx'.2.2] at hx_eq
    exact ⟨⟨y, ⟨hy_pos, le_csSup hY_bdd ⟨⟨hy_pos, hy_le⟩, x, hx, rfl⟩⟩, hx_eq.symm⟩, hx_irr⟩
  have h_rat_eq : ∀ q : ℚ, (q : ℝ) = α →
      alphaCylinder α a₀ε₀ S = (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} := by
    intro q hq_eq; refine Set.Subset.antisymm (fun x hx ↦ ?_) h_sub_cyl; subst hq_eq
    have hx' := (mem_alphaCylinder_iff (q : ℝ) a₀ε₀ S x).mp hx
    obtain ⟨_, _, hx_eq, _, W, hW_open, hy₀W, hW_Ioo, hW_prop⟩ :=
      exists_open_prefix_nhds_of_rat_cylinder q hx
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open _ hy₀W
    obtain ⟨y', hy'_irr, hy'_lo, _⟩ := exists_irrational_btwn
      (lt_add_of_pos_right (alphaOrbit (q : ℝ) x S.length) hε_pos)
    have hy'_W : y' ∈ W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy'_lo)]; linarith)
    have hp := hW_prop y' hy'_W
    have hp2 := (blockPrefixProps_iff _ _ _ _).mp hp.2
    have hy'_mem : y' ∈ Y := ⟨⟨(hW_Ioo hy'_W).1, (hW_Ioo hy'_W).2.le⟩,
      alphaBlockAction a₀ε₀ S y',
      (mem_alphaCylinder_iff (q : ℝ) a₀ε₀ S _).mpr
        ⟨(irrational_alphaBlockAction_iff hε₀ hS_signs hp.1).mpr hy'_irr, hp2.1, hp2.2.1⟩,
      hp2.2.2.1⟩
    exact ⟨⟨alphaOrbit (q : ℝ) x S.length,
      ⟨alphaOrbit_pos_of_irrational (α := (q : ℝ)) hx'.1 S.length,
        hy'_lo.trans_le (le_csSup hY_bdd hy'_mem)⟩, hx_eq.symm⟩, hx'.1⟩
  exact ⟨a₀ε₀, S, δ, η, hδ_pos, hδ_le_bar, hη_pos, hε₀, hS_signs, hdet, h0, hadm, h_mono_anti,
    h_nz_Ico, fun y hy ↦ (h_pref_Ioo y hy).2, h_img, h_sub_cyl, h_sup_cyl, hnonint, h_rat_eq⟩

/-- Single-branch rational cylinder construction (`\label{cilindri}`, `BCM.tex:462-477`): for
any $\alpha \in (0, 1]$, $r \in \mathbb{Q}$, and orientation sign $s \in \{1, -1\}$, there exists an
$\alpha$-admissible block `(a₀ε₀, S)` with `S · 0 = r`, strict monotonicity/antitonicity,
and prefix stability on `(0, δ)` (`δ ≤ alphaBar α`), with exact open interval image around `r`. -/
theorem exists_admissibleAlphaBlock_of_rat_sign_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ η : ℝ),
      0 < δ ∧ δ ≤ alphaBar α ∧ 0 < η ∧
      (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ IsAdmissibleAlphaBlock α a₀ε₀ S ∧
      (if s = 1 then StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)
        else StrictAntiOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ,
        (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
          alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
        alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
        alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
        (∀ j ≤ S.length,
          alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
          0 < alphaTailAction (S.drop j) y)) ∧
      (if s = 1 then alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)
        else alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo ((r : ℝ) - η) (r : ℝ)) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) ∧
      (r.den ≠ 1 → 1 ≤ S.length) := by
  obtain ⟨a₀ε₀, S, δ, η, hδ, hδ_bar, hη, hε₀, hS, hdet, h0, hadm, hma, hnz, hpref, himg, hsub,
    _, hnonint, _⟩ := exists_rat_block_maximal_of_sign hα0 hα1 r hs
  exact ⟨a₀ε₀, S, δ, η, hδ, hδ_bar, hη, hε₀, hS, hdet, h0, hadm, hma, hnz,
    fun y hy ↦ (blockPrefixProps_iff _ _ _ _).mp (hpref y hy), himg, hsub, hnonint⟩

/-- Single-branch rational cylinder construction: for any $\alpha \in [1/2, 1]$,
$r \in \mathbb{Q}$, and orientation sign $s \in \{1, -1\}$, there exists an $\alpha$-admissible
block `(a₀ε₀, S)` with `S · 0 = r`, strict monotonicity/antitonicity and prefix stability on
`(0, δ)`, and exact open interval image around `r`. -/
theorem exists_admissibleAlphaBlock_of_rat_sign {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ η : ℝ),
      0 < δ ∧ δ ≤ α ∧ 0 < η ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ IsAdmissibleAlphaBlock α a₀ε₀ S ∧
      (if s = 1 then StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)
        else StrictAntiOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ,
        (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
          alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
        alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
        alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
        (∀ j ≤ S.length,
          alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
          0 < alphaTailAction (S.drop j) y)) ∧
      (if s = 1 then alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)
        else alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo ((r : ℝ) - η) (r : ℝ)) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) ∧
      (r.den ≠ 1 → 1 ≤ S.length) := by
  obtain ⟨a₀ε₀, S, δ, η, hδ, hδ_bar, rest⟩ :=
    exists_admissibleAlphaBlock_of_rat_sign_of_pos (by linarith) hα1 r hs
  exact ⟨a₀ε₀, S, δ, η, hδ, by rwa [alphaBar_of_ge_half hα0] at hδ_bar, rest⟩

private lemma ne_of_blockCoeffs_det_pos_neg {a₀ε₀ a₀ε₀' : ℤ × ℤ} {S S' : List (ℤ × ℤ)}
    (h1 : (blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
      (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = 1)
    (h2 : (blockCoeffs a₀ε₀' S').2.1 * (blockCoeffs a₀ε₀' S').2.2.1 -
      (blockCoeffs a₀ε₀' S').1 * (blockCoeffs a₀ε₀' S').2.2.2 = -1) :
    (a₀ε₀, S) ≠ (a₀ε₀', S') := fun heq ↦ by
  have hc := congrArg (fun p ↦ blockCoeffs p.1 p.2) heq; dsimp only at hc; rw [hc] at h1; omega

/-- Two-branch rational expansion and maximal cylinder parametrization (`\label{cilindri}`,
`BCM.tex:462-477`): for every $\alpha \in (0, 1]$ and $r \in \mathbb{Q}$, there exist two distinct
$\alpha$-admissible blocks `(a₀ε₀, S)` (orientation-preserving) and `(a₀ε₀', S')`
(orientation-reversing) with $S \cdot 0 = r = S' \cdot 0$, prefix stability on $(0, \delta)$ and
$(0, \delta')$ (`δ, δ' ≤ alphaBar α`), and punctured-neighborhood coverage around $r$. -/
theorem exists_two_admissibleAlphaBlocks_of_rat_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' η η' : ℝ),
      (a₀ε₀, S) ≠ (a₀ε₀', S') ∧
      0 < δ ∧ δ ≤ alphaBar α ∧ 0 < δ' ∧ δ' ≤ alphaBar α ∧ 0 < η ∧ 0 < η' ∧
      (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      (a₀ε₀'.2 = 1 ∨ a₀ε₀'.2 = -1) ∧ (∀ p ∈ S', p.2 = 1 ∨ p.2 = -1) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ alphaBlockAction a₀ε₀' S' 0 = (r : ℝ) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ IsAdmissibleAlphaBlock α a₀ε₀' S' ∧
      StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      StrictAntiOn (alphaBlockAction a₀ε₀' S') (Ico 0 δ') ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧ (∀ y ∈ Ico 0 δ', AlphaTailNonzero S' y) ∧
      (∀ y ∈ Ioo 0 δ,
        (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
          alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
        alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
        alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
        (∀ j ≤ S.length,
          alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
          0 < alphaTailAction (S.drop j) y)) ∧
      (∀ y ∈ Ioo 0 δ',
        (alphaDigit α (alphaBlockAction a₀ε₀' S' y) 0,
          alphaSign α (alphaBlockAction a₀ε₀' S' y) 0) = a₀ε₀' ∧
        alphaPrefix α (alphaBlockAction a₀ε₀' S' y) S'.length = S' ∧
        alphaOrbit α (alphaBlockAction a₀ε₀' S' y) S'.length = y ∧
        (∀ j ≤ S'.length,
          alphaOrbit α (alphaBlockAction a₀ε₀' S' y) j = alphaTailAction (S'.drop j) y ∧
          0 < alphaTailAction (S'.drop j) y)) ∧
      (alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)) ∧
      (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ' = Ioo ((r : ℝ) - η') (r : ℝ)) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) ∧
      (alphaCylinder α a₀ε₀ S ⊆ (alphaBlockAction a₀ε₀ S '' Ioc 0 δ) ∩ {x | Irrational x}) ∧
      ((alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') ∩ {x | Irrational x} ⊆
        alphaCylinder α a₀ε₀' S') ∧
      (alphaCylinder α a₀ε₀' S' ⊆
        (alphaBlockAction a₀ε₀' S' '' Ioc 0 δ') ∩ {x | Irrational x}) ∧
      (r.den ≠ 1 → 1 ≤ S.length ∧ 1 ≤ S'.length) := by
  obtain ⟨a₀ε₀, S, δ, η, hδ, hδ_bar, hη, hε₀, hS, hdet, h0, hadm, hmono, hnz, hpref, himg,
    hsub, hsup, hnonint, _⟩ := exists_rat_block_maximal_of_sign hα0 hα1 r (Or.inl rfl)
  obtain ⟨a₀ε₀', S', δ', η', hδ', hδ'_bar, hη', hε₀', hS', hdet', h0', hadm', hanti, hnz', hpref',
    himg', hsub', hsup', hnonint', _⟩ := exists_rat_block_maximal_of_sign hα0 hα1 r (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide] at hmono himg hanti himg'
  exact ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', ne_of_blockCoeffs_det_pos_neg hdet hdet', hδ, hδ_bar,
    hδ', hδ'_bar, hη, hη', hε₀, hS, hε₀', hS', h0, h0', hadm, hadm', hmono, hanti, hnz, hnz',
    fun y hy ↦ (blockPrefixProps_iff _ _ _ _).mp (hpref y hy),
    fun y hy ↦ (blockPrefixProps_iff _ _ _ _).mp (hpref' y hy),
    himg, himg', hsub, hsup, hsub', hsup', fun hden ↦ ⟨hnonint hden, hnonint' hden⟩⟩

/-- Two-branch rational expansion and maximal cylinder parametrization: for every
$\alpha \in [1/2, 1]$ and $r \in \mathbb{Q}$, there exist two distinct $\alpha$-admissible blocks
`(a₀ε₀, S)` (orientation-preserving) and `(a₀ε₀', S')` (orientation-reversing) with
$S \cdot 0 = r = S' \cdot 0$, prefix stability on $(0, \delta)$ and $(0, \delta')$, and
punctured-neighborhood coverage around $r$. -/
theorem exists_two_admissibleAlphaBlocks_of_rat {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' η η' : ℝ),
      (a₀ε₀, S) ≠ (a₀ε₀', S') ∧
      0 < δ ∧ δ ≤ α ∧ 0 < δ' ∧ δ' ≤ α ∧ 0 < η ∧ 0 < η' ∧
      (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      (a₀ε₀'.2 = 1 ∨ a₀ε₀'.2 = -1) ∧ (∀ p ∈ S', p.2 = 1 ∨ p.2 = -1) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ alphaBlockAction a₀ε₀' S' 0 = (r : ℝ) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ IsAdmissibleAlphaBlock α a₀ε₀' S' ∧
      StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      StrictAntiOn (alphaBlockAction a₀ε₀' S') (Ico 0 δ') ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧ (∀ y ∈ Ico 0 δ', AlphaTailNonzero S' y) ∧
      (∀ y ∈ Ioo 0 δ,
        (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
          alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
        alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
        alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
        (∀ j ≤ S.length,
          alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
          0 < alphaTailAction (S.drop j) y)) ∧
      (∀ y ∈ Ioo 0 δ',
        (alphaDigit α (alphaBlockAction a₀ε₀' S' y) 0,
          alphaSign α (alphaBlockAction a₀ε₀' S' y) 0) = a₀ε₀' ∧
        alphaPrefix α (alphaBlockAction a₀ε₀' S' y) S'.length = S' ∧
        alphaOrbit α (alphaBlockAction a₀ε₀' S' y) S'.length = y ∧
        (∀ j ≤ S'.length,
          alphaOrbit α (alphaBlockAction a₀ε₀' S' y) j = alphaTailAction (S'.drop j) y ∧
          0 < alphaTailAction (S'.drop j) y)) ∧
      (alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)) ∧
      (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ' = Ioo ((r : ℝ) - η') (r : ℝ)) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) ∧
      (alphaCylinder α a₀ε₀ S ⊆ (alphaBlockAction a₀ε₀ S '' Ioc 0 δ) ∩ {x | Irrational x}) ∧
      ((alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') ∩ {x | Irrational x} ⊆
        alphaCylinder α a₀ε₀' S') ∧
      (alphaCylinder α a₀ε₀' S' ⊆
        (alphaBlockAction a₀ε₀' S' '' Ioc 0 δ') ∩ {x | Irrational x}) ∧
      (r.den ≠ 1 → 1 ≤ S.length ∧ 1 ≤ S'.length) := by
  obtain ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', hne, hδ, hδ_bar, hδ', hδ'_bar, rest⟩ :=
    exists_two_admissibleAlphaBlocks_of_rat_of_pos (by linarith) hα1 r
  exact ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', hne, hδ, by rwa [alphaBar_of_ge_half hα0] at hδ_bar,
    hδ', by rwa [alphaBar_of_ge_half hα0] at hδ'_bar, rest⟩

/-- Exact cylinder image equality (`\label{cilindri}`, `BCM.tex:462-477`) for rational
$\alpha = q \in \mathbb{Q} \cap (0, 1]$ at any rational point $r \in \mathbb{Q}$. -/
theorem exists_two_admissibleAlphaBlocks_of_rat_eq_image_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' η η' : ℝ),
      (a₀ε₀, S) ≠ (a₀ε₀', S') ∧
      0 < δ ∧ δ ≤ alphaBar (q : ℝ) ∧ 0 < δ' ∧ δ' ≤ alphaBar (q : ℝ) ∧ 0 < η ∧ 0 < η' ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ alphaBlockAction a₀ε₀' S' 0 = (r : ℝ) ∧
      IsAdmissibleAlphaBlock (q : ℝ) a₀ε₀ S ∧ IsAdmissibleAlphaBlock (q : ℝ) a₀ε₀' S' ∧
      StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      StrictAntiOn (alphaBlockAction a₀ε₀' S') (Ico 0 δ') ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧ (∀ y ∈ Ico 0 δ', AlphaTailNonzero S' y) ∧
      (alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)) ∧
      (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ' = Ioo ((r : ℝ) - η') (r : ℝ)) ∧
      alphaCylinder (q : ℝ) a₀ε₀ S = (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ∧
      alphaCylinder (q : ℝ) a₀ε₀' S' =
        (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') ∩ {x | Irrational x} ∧
      (r.den ≠ 1 → 1 ≤ S.length ∧ 1 ≤ S'.length) := by
  obtain ⟨a₀ε₀, S, δ, η, hδ, hδ_bar, hη, _, _, hdet, h0, hadm, hmono, hnz, _, himg, _, _,
    hnonint, hrat⟩ := exists_rat_block_maximal_of_sign hα0 hα1 r (Or.inl rfl)
  obtain ⟨a₀ε₀', S', δ', η', hδ', hδ'_bar, hη', _, _, hdet', h0', hadm', hanti, hnz', _, himg', _,
    _, hnonint', hrat'⟩ := exists_rat_block_maximal_of_sign hα0 hα1 r (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide] at hmono himg hanti himg'
  exact ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', ne_of_blockCoeffs_det_pos_neg hdet hdet', hδ, hδ_bar,
    hδ', hδ'_bar, hη, hη', h0, h0', hadm, hadm', hmono, hanti, hnz, hnz', himg, himg', hrat q rfl,
    hrat' q rfl, fun hden ↦ ⟨hnonint hden, hnonint' hden⟩⟩

/-- Exact cylinder image equality for rational $\alpha = q \in \mathbb{Q} \cap [1/2, 1]$ at
any rational point $r \in \mathbb{Q}$. -/
theorem exists_two_admissibleAlphaBlocks_of_rat_eq_image (q : ℚ) (hα0 : 1 / 2 ≤ (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' η η' : ℝ),
      (a₀ε₀, S) ≠ (a₀ε₀', S') ∧
      0 < δ ∧ δ ≤ (q : ℝ) ∧ 0 < δ' ∧ δ' ≤ (q : ℝ) ∧ 0 < η ∧ 0 < η' ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧ alphaBlockAction a₀ε₀' S' 0 = (r : ℝ) ∧
      IsAdmissibleAlphaBlock (q : ℝ) a₀ε₀ S ∧ IsAdmissibleAlphaBlock (q : ℝ) a₀ε₀' S' ∧
      StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      StrictAntiOn (alphaBlockAction a₀ε₀' S') (Ico 0 δ') ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧ (∀ y ∈ Ico 0 δ', AlphaTailNonzero S' y) ∧
      (alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)) ∧
      (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ' = Ioo ((r : ℝ) - η') (r : ℝ)) ∧
      alphaCylinder (q : ℝ) a₀ε₀ S = (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ∧
      alphaCylinder (q : ℝ) a₀ε₀' S' =
        (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') ∩ {x | Irrational x} ∧
      (r.den ≠ 1 → 1 ≤ S.length ∧ 1 ≤ S'.length) := by
  obtain ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', hne, hδ, hδ_bar, hδ', hδ'_bar, rest⟩ :=
    exists_two_admissibleAlphaBlocks_of_rat_eq_image_of_pos q (by linarith) hα1 r
  exact ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', η, η', hne, hδ, by rwa [alphaBar_of_ge_half hα0] at hδ_bar,
    hδ', by rwa [alphaBar_of_ge_half hα0] at hδ'_bar, rest⟩

/-- Cylinder displacement lower bound (`\eqref{y}`, `BCM.tex:494-500`): for $\alpha \in (0, 1]$
and $y \in (0, 1]$ generating the admissible prefix `((a₀, ε₀); S)` of `x = S · y`,
`y / (4 * q_n^2) ≤ |S · y - S · 0|`. -/
theorem abs_alphaBlockAction_sub_zero_ge_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {y : ℝ}
    (h₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hy_irr : Irrational y)
    (h0nz : AlphaTailNonzero S 0) (hynz : AlphaTailNonzero S y)
    (hpref : (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
        alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
      alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S) :
    1 / (4 * (alphaDenSeq α (alphaBlockAction a₀ε₀ S y) S.length : ℝ) ^ 2) * y ≤
      |alphaBlockAction a₀ε₀ S y - alphaBlockAction a₀ε₀ S 0| := by
  set x := alphaBlockAction a₀ε₀ S y; set res := blockCoeffs a₀ε₀ S
  have hx_irr : Irrational x := (irrational_alphaBlockAction_iff h₀ hS hynz).mpr hy_irr
  have hsub := alphaBlockAction_sub a₀ε₀ S h0nz hynz; rw [sub_zero] at hsub
  have hcoeff := blockCoeffs_alphaPrefix α x S.length; rw [hpref.1, hpref.2] at hcoeff
  have hdet_abs : |((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ)| = 1 := by
    rcases blockCoeffs_det h₀ hS with h | h <;> rw [h] <;> norm_num
  have hQ_eq : (res.2.2.1 : ℝ) = alphaDenSeq α x S.length := by
    exact_mod_cast congrArg (fun t ↦ t.2.2.1) hcoeff
  have hQ'_eq : (res.2.2.2 : ℝ) =
      ((alphaDenPrev α x S.length * alphaSign α x S.length : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun t ↦ t.2.2.2) hcoeff
  have hbd_y := alphaDen_linear_bounds_of_pos hα0 hα1 hx_irr S.length hy0.le hy1
  have hbd_0 := alphaDen_linear_bounds_of_pos hα0 hα1 hx_irr S.length le_rfl zero_le_one
  rw [← hQ_eq, ← hQ'_eq] at hbd_y hbd_0
  have hQ_pos : 0 < (res.2.2.1 : ℝ) := by linarith [hbd_0.1]
  have hden_y_pos : 0 < (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y := by linarith [hbd_y.1]
  have hprod_le : ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) *
      ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * 0) ≤ 4 * (res.2.2.1 : ℝ) ^ 2 := by
    nlinarith [hQ_pos, hden_y_pos, hbd_y.2, hbd_0.2]
  have hden_prod_pos : 0 < ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) *
      ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * 0) := mul_pos hden_y_pos (by simpa using hQ_pos)
  rw [hsub, abs_div, abs_mul, hdet_abs, one_mul, abs_of_pos hy0, abs_of_pos hden_prod_pos,
    one_div_mul_eq_div, div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (hQ_eq ▸ hQ_pos)))
      hden_prod_pos, ← hQ_eq]
  exact mul_le_mul_of_nonneg_left hprod_le hy0.le

/-- Cylinder displacement lower bound: for $y \in (0, 1]$ generating the admissible prefix
`((a₀, ε₀); S)` of `x = S · y` when $\alpha \in [1/2, 1]$,
`y / (4 * q_n^2) ≤ |S · y - S · 0|`. -/
theorem abs_alphaBlockAction_sub_zero_ge {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {y : ℝ}
    (h₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hy_irr : Irrational y)
    (h0nz : AlphaTailNonzero S 0) (hynz : AlphaTailNonzero S y)
    (hpref : (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
        alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
      alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S) :
    1 / (4 * (alphaDenSeq α (alphaBlockAction a₀ε₀ S y) S.length : ℝ) ^ 2) * y ≤
      |alphaBlockAction a₀ε₀ S y - alphaBlockAction a₀ε₀ S 0| :=
  abs_alphaBlockAction_sub_zero_ge_of_pos (by linarith) hα1 h₀ hS hy0 hy1 hy_irr h0nz hynz hpref

end MaximalCylinders

/-! ### Lemma 2.2: Boundary and Empty-Tail Counterexamples -/

section Lemma22Counterexamples

private lemma sqrt_two_inv_props :
    1 / 2 < (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < 1 ∧ Irrational (Real.sqrt 2)⁻¹ := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨?_, inv_lt_one_of_one_lt₀ hgt1, irrational_sqrt_two.inv⟩
  rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
  exact hlt2

private lemma one_add_sqrt_two_inv_inv_props :
    let α := (Real.sqrt 2)⁻¹
    1 / 2 < (1 + α)⁻¹ ∧ (1 + α)⁻¹ < α ∧ Irrational (1 + α)⁻¹ := by
  intro α
  obtain ⟨hα0, _, hirr⟩ := sqrt_two_inv_props
  have hα_pos : 0 < α := by linarith
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  have h1_lt : 1 / 2 < (1 + α)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (by linarith)]
    linarith
  have hlt_α : (1 + α)⁻¹ < α := by
    have h1 : α⁻¹ < 1 + α := by rw [inv_inv]; linarith
    exact ((inv_lt_inv₀ (by linarith) (inv_pos.mpr hα_pos)).mpr h1).trans_eq (inv_inv α)
  have hirr_sum : Irrational (1 + α) := by
    simpa [add_comm] using hirr.add_intCast 1
  exact ⟨h1_lt, hlt_α, hirr_sum.inv⟩

/-- Explicit Lemma 2.2 boundary counterexample: for irrational $\alpha = (\sqrt{2})^{-1} \in
(1/2, 1)$ and $r = 1/2$, the orientation-preserving cylinder $I_{((0,1); [(2,-1)])}$ contains
its irrational right endpoint $(1 + \alpha)^{-1} = S \cdot (1 - \alpha)$ (`Ioc 0 (1 - α)`),
so it does not equal `S '' Ioo 0 δ` (nor `(S '' Ioo 0 δ) ∩ {x | Irrational x}`) for any
$\delta > 0$. -/
theorem not_lemma_2_2_open_eq_explicit :
    let α := (Real.sqrt 2)⁻¹
    (1 + α)⁻¹ ∈ alphaCylinder α (0, 1) [(2, -1)] ∧
    ∀ δ : ℝ, 0 < δ →
      alphaCylinder α (0, 1) [(2, -1)] ≠
        (alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ) ∩ {x | Irrational x} ∧
      alphaCylinder α (0, 1) [(2, -1)] ≠ alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ := by
  intro α
  obtain ⟨hα0, hα1, _⟩ := sqrt_two_inv_props
  obtain ⟨hx0, hxα, hx_irr⟩ := one_add_sqrt_two_inv_inv_props
  set xStar : ℝ := (1 + α)⁻¹
  have hd0 : alphaDigit α xStar 0 = 0 := by
    rw [alphaDigit_zero, alphaBar_of_ge_half hα0.le]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hs0 : alphaSign α xStar 0 = 1 := by
    rw [alphaSign_zero, hd0, Int.cast_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
  have horb0 : alphaOrbit α xStar 0 = xStar := by
    rw [alphaOrbit_zero, alphaMod_eq_self hα1.le (by linarith) hxα]
  have hxinv : xStar⁻¹ = 1 + α := inv_inv _
  have horb0_ne : alphaOrbit α xStar 0 ≠ 0 := by rw [horb0]; linarith
  have hd1 : alphaDigit α xStar 1 = 2 := by
    rw [alphaDigit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h horb0_ne), horb0, hxinv]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; norm_num, by push_cast; norm_num⟩
  have hs1 : alphaSign α xStar 1 = -1 := by
    rw [alphaSign_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h horb0_ne), horb0, hd1,
      Int.cast_ofNat, hxinv]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
  have hmem : xStar ∈ alphaCylinder α (0, 1) [(2, -1)] := by
    refine (mem_alphaCylinder_iff α (0, 1) [(2, -1)] xStar).mpr ⟨hx_irr, Prod.ext hd0 hs0, ?_⟩
    rw [List.length_singleton, alphaPrefix_succ, alphaPrefix_zero, List.nil_append, hd1, hs1]
  refine ⟨hmem, fun δ hδ ↦ ?_⟩
  have hneq_irr : alphaCylinder α (0, 1) [(2, -1)] ≠
      (alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ) ∩ {x | Irrational x} := by
    intro heq
    by_cases hδ_le : δ ≤ 1 - α
    · have hin : xStar ∈ alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ := by
        have hmem' : xStar ∈ (alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ) ∩
            {x | Irrational x} := by
          rw [← heq]; exact hmem
        exact hmem'.1
      obtain ⟨y, hy, hy_eq⟩ := hin
      simp only [alphaBlockAction_def, alphaTailAction_cons, alphaTailAction_nil, Int.cast_zero,
        Int.cast_one, Int.cast_ofNat, Int.cast_neg, zero_add, one_mul, neg_one_mul] at hy_eq
      have hy_eq' : 2 + -y = 1 + α := by
        simpa [xStar] using congrArg Inv.inv hy_eq
      linarith [hy.2]
    · push Not at hδ_le
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hgt1 : 1 < Real.sqrt 2 := by nlinarith
      have hlt2 : Real.sqrt 2 < 2 := by nlinarith
      have hα_mul : α * Real.sqrt 2 = 1 := inv_mul_cancel₀ hpos.ne'
      have hlt_end : 1 - α < 2 - Real.sqrt 2 := by nlinarith
      obtain ⟨y, hy_irr, hy_lo, hy_hi⟩ := exists_irrational_btwn (lt_min hδ_le hlt_end)
      have hy_δ : y < δ := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have hy_2 : y < 2 - Real.sqrt 2 := lt_of_lt_of_le hy_hi (min_le_right _ _)
      have hy_pos : 0 < y := by linarith
      have hy_sub_pos : 0 < 2 - y := by linarith
      set x := alphaBlockAction (0, 1) [(2, -1)] y
      have hx_eq : x = (2 - y)⁻¹ := by
        simp [x, alphaBlockAction_def, alphaTailAction_cons, alphaTailAction_nil, sub_eq_add_neg]
      have hx_irr' : Irrational x := by
        rw [hx_eq]
        have hsub_irr : Irrational (2 - y) := by
          simpa [sub_eq_add_neg, add_comm] using hy_irr.neg.add_intCast 2
        exact hsub_irr.inv
      have hx_in : x ∈ (alphaBlockAction (0, 1) [(2, -1)] '' Ioo 0 δ) ∩ {x | Irrational x} :=
        ⟨⟨y, ⟨hy_pos, hy_δ⟩, rfl⟩, hx_irr'⟩
      rw [← heq, mem_alphaCylinder_iff] at hx_in
      have hx_d1 : alphaDigit α x 1 = 2 := by
        have hp := hx_in.2.2
        simp only [alphaPrefix_def, List.length_singleton, List.range_one, List.map_cons,
          List.map_nil, zero_add, List.cons.injEq, Prod.mk.injEq, and_true] at hp
        exact hp.1
      have hx_lo : 1 / 2 < x := by
        rw [hx_eq, one_div, inv_lt_inv₀ (by norm_num) hy_sub_pos]
        linarith
      have hx_lt_α : x < α := by
        have hα_inv : α⁻¹ = Real.sqrt 2 := inv_inv _
        rw [hx_eq, ← inv_inv α, inv_lt_inv₀ hy_sub_pos (inv_pos.mpr (by linarith)), hα_inv]
        linarith
      have hx_orb0 : alphaOrbit α x 0 = x := by
        rw [alphaOrbit_zero, alphaMod_eq_self hα1.le (by linarith) hx_lt_α]
      have hx_inv_eq : x⁻¹ = 2 - y := by rw [hx_eq, inv_inv]
      have hx_orb0_ne : alphaOrbit α x 0 ≠ 0 := by rw [hx_orb0]; linarith
      have hx_d1' : alphaDigit α x 1 = 1 := by
        rw [alphaDigit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_orb0_ne), hx_orb0,
          hx_inv_eq]
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
  refine ⟨hneq_irr, fun heq ↦ ?_⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hδ
  have hq_in : alphaBlockAction (0, 1) [(2, -1)] (q : ℝ) ∈
      alphaCylinder α (0, 1) [(2, -1)] := by
    rw [heq]; exact ⟨(q : ℝ), ⟨hq_lo, hq_hi⟩, rfl⟩
  rw [mem_alphaCylinder_iff] at hq_in
  have hrat_val : alphaBlockAction (0, 1) [(2, -1)] (q : ℝ) = (((2 - q : ℚ)⁻¹ : ℚ) : ℝ) := by
    simp [alphaBlockAction_def, alphaTailAction_cons, alphaTailAction_nil, sub_eq_add_neg]
  rw [hrat_val] at hq_in
  exact hq_in.1.ne_rat _ rfl

/-- General Lemma 2.2 open-interval counterexample at $\alpha = (\sqrt{2})^{-1}$ and $r = 1/2$:
no orientation-preserving block `((a₀, ε₀); S)` with `S · 0 = 1/2` satisfies open-interval
equality `alphaCylinder α a₀ε₀ S = (S '' Ioo 0 δ) ∩ {x | Irrational x}` (or `= S '' Ioo 0 δ`)
for any $\delta > 0$. -/
theorem not_lemma_2_2_open_eq_at_half :
    ¬ ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      alphaBlockAction a₀ε₀ S 0 = (1 / 2 : ℝ) ∧
      StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (alphaCylinder (Real.sqrt 2)⁻¹ a₀ε₀ S =
          (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ∨
        alphaCylinder (Real.sqrt 2)⁻¹ a₀ε₀ S = alphaBlockAction a₀ε₀ S '' Ioo 0 δ) := by
  rintro ⟨a₀ε₀, S, δ, hδ, hε₀, hS, h0, hmono, hnz, heq_or⟩
  set α := (Real.sqrt 2)⁻¹
  obtain ⟨hα0, hα1, _⟩ := sqrt_two_inv_props
  obtain ⟨hx0, hxα, _⟩ := one_add_sqrt_two_inv_inv_props
  have hcont : ContinuousAt (alphaBlockAction a₀ε₀ S) 0 := by
    rw [show alphaBlockAction a₀ε₀ S = fun y : ℝ ↦ (a₀ε₀.1 : ℝ) +
        (a₀ε₀.2 : ℝ) * alphaTailAction S y from funext (alphaBlockAction_def a₀ε₀ S)]
    exact continuousAt_const.add
      (continuousAt_const.mul (continuousAt_alphaTailAction (hnz 0 ⟨le_rfl, hδ⟩)))
  have hdiff_pos : 0 < (1 + α)⁻¹ - (1 / 2 : ℝ) := by linarith
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont ((1 + α)⁻¹ - 1 / 2) hdiff_pos
  obtain ⟨y, hy_irr, hy_lo, hy_hi⟩ := exists_irrational_btwn (lt_min hδ hδ₁)
  have hy_δ : y < δ := lt_of_lt_of_le hy_hi (min_le_left _ _)
  have hy_δ₁ : y < δ₁ := lt_of_lt_of_le hy_hi (min_le_right _ _)
  set x := alphaBlockAction a₀ε₀ S y
  have hx_lo : 1 / 2 < x := by
    rw [← h0]; exact hmono ⟨le_rfl, hδ⟩ ⟨hy_lo.le, hy_δ⟩ hy_lo
  have hx_hi : x < (1 + α)⁻¹ := by
    have hdist : dist y 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_lo]
      exact hy_δ₁
    have hd := hball hdist
    rw [Real.dist_eq, h0, abs_of_pos (sub_pos.mpr hx_lo)] at hd
    linarith
  have hx_lt_α : x < α := hx_hi.trans hxα
  have hx_irr : Irrational x :=
    (irrational_alphaBlockAction_iff hε₀ hS (hnz y ⟨hy_lo.le, hy_δ⟩)).mpr hy_irr
  have hx_cyl : x ∈ alphaCylinder α a₀ε₀ S := by
    rcases heq_or with heq | heq <;> rw [heq]
    · exact ⟨⟨y, ⟨hy_lo, hy_δ⟩, rfl⟩, hx_irr⟩
    · exact ⟨y, ⟨hy_lo, hy_δ⟩, rfl⟩
  rw [mem_alphaCylinder_iff] at hx_cyl
  have hd0 : alphaDigit α x 0 = 0 := by
    rw [alphaDigit_zero, alphaBar_of_ge_half hα0.le]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hs0 : alphaSign α x 0 = 1 := by
    rw [alphaSign_zero, hd0, Int.cast_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
  have ha₀ε₀ : a₀ε₀ = (0, 1) := hx_cyl.2.1.symm.trans (Prod.ext hd0 hs0)
  have horb0 : alphaOrbit α x 0 = x := by
    rw [alphaOrbit_zero, alphaMod_eq_self hα1.le (by linarith) hx_lt_α]
  have hxinv_lo : 1 + α < x⁻¹ := by
    rw [← inv_inv (1 + α), inv_lt_inv₀ (by linarith) (by linarith)]
    exact hx_hi
  have hxinv_hi : x⁻¹ < 2 := by
    exact (inv_lt_comm₀ (by linarith : 0 < x) (by norm_num : (0 : ℝ) < 2)).mpr
      (by norm_num; exact hx_lo)
  have horb0_ne : alphaOrbit α x 0 ≠ 0 := by rw [horb0]; linarith
  have hd1 : alphaDigit α x 1 = 2 := by
    rw [alphaDigit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h horb0_ne), horb0]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hs1 : alphaSign α x 1 = -1 := by
    rw [alphaSign_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h horb0_ne), horb0, hd1,
      Int.cast_ofNat]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
  cases S with
  | nil =>
    rw [ha₀ε₀, alphaBlockAction_nil, Int.cast_zero, zero_add, Int.cast_one, one_mul] at h0
    norm_num at h0
  | cons p T =>
    have hp_eq : p = (2, -1) := by
      have hget := alphaPrefix_getElem α x ((p :: T).length) (i := 0) (by simp)
      simp only [hx_cyl.2.2, List.getElem_cons_zero, zero_add] at hget
      rw [hget, hd1, hs1]
    subst hp_eq
    have hT0 : alphaTailAction T 0 = 0 := by
      rw [ha₀ε₀, alphaBlockAction_def, alphaTailAction_cons, Int.cast_zero, zero_add,
        Int.cast_one, one_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← one_div] at h0
      have hdiv : ((2 : ℝ) + -alphaTailAction T 0) = 2 := by
        have := congrArg Inv.inv h0
        simpa using this
      linarith
    have hT_nil : T = [] := by
      cases T with
      | nil => rfl
      | cons q T' =>
        exfalso
        have hnzT := ((alphaTailNonzero_cons _ _ _ 0).mp (hnz 0 ⟨le_rfl, hδ⟩)).2
        have hnz_q := ((alphaTailNonzero_cons q.1 q.2 T' 0).mp hnzT).1
        rw [alphaTailAction_cons] at hT0
        exact hnz_q (inv_eq_zero.mp hT0)
    subst hT_nil
    rw [ha₀ε₀] at heq_or
    rcases heq_or with heq | heq
    · exact (not_lemma_2_2_open_eq_explicit.2 δ hδ).1 heq
    · exact (not_lemma_2_2_open_eq_explicit.2 δ hδ).2 heq

/-- Integer-$r$ empty-tail counterexample for Lemma 2.2 (`\label{cilindri}`, `BCM.tex:462-477`):
at $r = 0 \in \mathbb{Z}$ and any $\alpha \in (0, 1]$, no orientation-preserving block with
nonempty tail `1 ≤ S.length` and `S · 0 = 0` maps `(Ioo 0 δ) ∩ Irrational` into
`alphaCylinder α a₀ε₀ S`, explaining why `r.den ≠ 1 → 1 ≤ S.length` is sharp. -/
theorem not_lemma_2_2_nonempty_tail_at_zero_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ 1 ≤ S.length ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      alphaBlockAction a₀ε₀ S 0 = 0 ∧ StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) := by
  rintro ⟨a₀ε₀, S, δ, hδ, hlen, hε₀, hS, h0, hmono, hnz, hsub⟩
  cases S with
  | nil => simp at hlen
  | cons p rest =>
    have hcont : ContinuousAt (alphaBlockAction a₀ε₀ (p :: rest)) 0 := by
      rw [show alphaBlockAction a₀ε₀ (p :: rest) = fun y : ℝ ↦ (a₀ε₀.1 : ℝ) +
          (a₀ε₀.2 : ℝ) * alphaTailAction (p :: rest) y from
        funext (alphaBlockAction_def a₀ε₀ (p :: rest))]
      exact continuousAt_const.add
        (continuousAt_const.mul (continuousAt_alphaTailAction (hnz 0 ⟨le_rfl, hδ⟩)))
    set ε : ℝ := min α (1 / (|(p.1 : ℝ)| + 2))
    have hε_pos : 0 < ε := lt_min hα0 (by positivity)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε_pos
    obtain ⟨y, hy_irr, hy_lo, hy_hi⟩ := exists_irrational_btwn (lt_min hδ hδ₁)
    have hy_δ : y < δ := lt_of_lt_of_le hy_hi (min_le_left _ _)
    have hy_δ₁ : y < δ₁ := lt_of_lt_of_le hy_hi (min_le_right _ _)
    set x := alphaBlockAction a₀ε₀ (p :: rest) y
    have hx_pos : 0 < x := by
      rw [← h0]; exact hmono ⟨le_rfl, hδ⟩ ⟨hy_lo.le, hy_δ⟩ hy_lo
    have hx_lt_ε : x < ε := by
      have hdist : dist y 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy_lo]
        exact hy_δ₁
      have hd := hball hdist
      rw [Real.dist_eq, h0, sub_zero, abs_of_pos hx_pos] at hd
      exact hd
    have hx_lt_α : x < α := hx_lt_ε.trans_le (min_le_left _ _)
    have hx_lt_inv : x < 1 / (|(p.1 : ℝ)| + 2) := hx_lt_ε.trans_le (min_le_right _ _)
    have hx_irr : Irrational x :=
      (irrational_alphaBlockAction_iff hε₀ hS (hnz y ⟨hy_lo.le, hy_δ⟩)).mpr hy_irr
    have hx_cyl : x ∈ alphaCylinder α a₀ε₀ (p :: rest) :=
      hsub ⟨⟨y, ⟨hy_lo, hy_δ⟩, rfl⟩, hx_irr⟩
    rw [mem_alphaCylinder_iff] at hx_cyl
    have hx_d1 : alphaDigit α x 1 = p.1 := by
      have hget := alphaPrefix_getElem α x ((p :: rest).length) (i := 0) (by simp)
      simp only [hx_cyl.2.2, List.getElem_cons_zero, zero_add] at hget
      exact (Prod.ext_iff.mp hget.symm).1
    have hx_orb0 : alphaOrbit α x 0 = x := by
      rw [alphaOrbit_zero, alphaMod_eq_self hα1 hx_pos.le hx_lt_α]
    have hx_inv_gt : (p.1 : ℝ) + 2 < x⁻¹ := by
      have hden_pos : 0 < |(p.1 : ℝ)| + 2 := by positivity
      have hinv := (lt_inv_comm₀ hden_pos hx_pos).mpr (by simpa [one_div] using hx_lt_inv)
      have hle : (p.1 : ℝ) + 2 ≤ |(p.1 : ℝ)| + 2 := add_le_add_left (le_abs_self _) 2
      linarith
    have hx_orb0_ne : alphaOrbit α x 0 ≠ 0 := by rw [hx_orb0]; exact hx_pos.ne'
    have hd1_ge : p.1 + 1 ≤ alphaDigit α x 1 := by
      rw [alphaDigit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_orb0_ne), hx_orb0,
        Int.le_floor]
      push_cast
      linarith
    omega

/-- Integer-$r$ empty-tail counterexample for Lemma 2.2: at $r = 0 \in \mathbb{Z}$ and any
$\alpha \in [1/2, 1]$, no orientation-preserving block with nonempty tail `1 ≤ S.length`
and `S · 0 = 0` maps `(Ioo 0 δ) ∩ Irrational` into `alphaCylinder α a₀ε₀ S`, explaining why
`r.den ≠ 1 → 1 ≤ S.length` is sharp. -/
theorem not_lemma_2_2_nonempty_tail_at_zero {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    ¬ ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ 1 ≤ S.length ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      alphaBlockAction a₀ε₀ S 0 = 0 ∧ StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      ((alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∩ {x | Irrational x} ⊆ alphaCylinder α a₀ε₀ S) :=
  not_lemma_2_2_nonempty_tail_at_zero_of_pos (by linarith) hα1

end Lemma22Counterexamples

/-! ### Smoothness on Cylinders -/

section CylinderSmoothness

/-- Smoothness of `alphaTailAction S` on any set where `AlphaTailNonzero` holds. -/
theorem contDiffOn_alphaTailAction (S : List (ℤ × ℤ)) {U : Set ℝ}
    (hU : ∀ y ∈ U, AlphaTailNonzero S y) : ContDiffOn ℝ ⊤ (alphaTailAction S) U := by
  induction S with
  | nil =>
    rw [show alphaTailAction [] = id from funext alphaTailAction_nil]; exact contDiffOn_id
  | cons p rest ih =>
    rcases p with ⟨a, ε⟩
    have heq : alphaTailAction ((a, ε) :: rest) =
        fun y : ℝ ↦ ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ :=
      funext fun y ↦ alphaTailAction_cons a ε rest y
    exact heq ▸ (contDiffOn_const.add (contDiffOn_const.mul (ih fun y hy ↦
      ((alphaTailNonzero_cons a ε rest y).mp (hU y hy)).2))).inv
        fun y hy ↦ ((alphaTailNonzero_cons a ε rest y).mp (hU y hy)).1

/-- Smoothness of `alphaBlockAction a₀ε₀ S` on any set where `AlphaTailNonzero` holds. -/
theorem contDiffOn_alphaBlockAction (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) {U : Set ℝ}
    (hU : ∀ y ∈ U, AlphaTailNonzero S y) : ContDiffOn ℝ ⊤ (alphaBlockAction a₀ε₀ S) U := by
  rw [show alphaBlockAction a₀ε₀ S =
      fun y : ℝ ↦ (a₀ε₀.1 : ℝ) + (a₀ε₀.2 : ℝ) * alphaTailAction S y from
    funext (alphaBlockAction_def a₀ε₀ S)]
  exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_alphaTailAction S hU))

/-- Smoothness of the pulled-back partial sum `y ↦ brjunoPartialSum α (S · y) S.length` on any
set `U` where the orbit coincides with positive tail Möbius actions. -/
theorem contDiffOn_brjunoPartialSum_alphaBlockAction (α : ℝ) (a₀ε₀ : ℤ × ℤ)
    (S : List (ℤ × ℤ)) {U : Set ℝ} (hNZ : ∀ y ∈ U, AlphaTailNonzero S y)
    (hPos : ∀ y ∈ U, ∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) y)
    (hOrb : ∀ y ∈ U, ∀ j ≤ S.length,
      alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y) :
    ContDiffOn ℝ ⊤ (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀ S y) S.length) U := by
  have horb : ∀ j ≤ S.length, ContDiffOn ℝ ⊤
      (fun y ↦ alphaOrbit α (alphaBlockAction a₀ε₀ S y) j) U := fun j hj ↦
    (contDiffOn_alphaTailAction (S.drop j) fun y hy ↦ alphaTailNonzero_drop (hNZ y hy) j).congr
      fun y hy ↦ hOrb y hy j hj
  have hbeta : ∀ j ≤ S.length, ContDiffOn ℝ ⊤
      (fun y ↦ alphaBeta α (alphaBlockAction a₀ε₀ S y) j) U := fun j ↦ by
    induction j with
    | zero => intro _; simpa [alphaBeta_zero] using contDiffOn_const
    | succ k ih => intro hk; simpa [alphaBeta_succ] using (ih (by omega)).mul (horb k (by omega))
  rw [show (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀ S y) S.length) = fun y ↦
    ∑ j ∈ Finset.range (S.length + 1), alphaBeta α (alphaBlockAction a₀ε₀ S y) j *
      Real.log (1 / alphaOrbit α (alphaBlockAction a₀ε₀ S y) j) from
    funext fun y ↦ brjunoPartialSum_def _ _ _]
  refine ContDiffOn.sum fun j hj ↦ ?_; have hjle := Finset.mem_range_succ_iff.mp hj
  refine (hbeta j hjle).mul (Real.contDiffOn_log.comp (contDiffOn_const.div (horb j hjle)
    fun y hy ↦ hOrb y hy j hjle ▸ (hPos y hy j hjle).ne') fun y hy ↦ ?_)
  simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
  exact hOrb y hy j hjle ▸ (hPos y hy j hjle).ne'

private lemma mobius_inv_props {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)}
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) {z y : ℝ}
    (hynz : AlphaTailNonzero S y) (hy_eq : alphaBlockAction a₀ε₀ S y = z) :
    let res := blockCoeffs a₀ε₀ S
    (res.2.1 : ℝ) - z * (res.2.2.2 : ℝ) ≠ 0 ∧
    (z * (res.2.2.1 : ℝ) - (res.1 : ℝ)) / ((res.2.1 : ℝ) - z * (res.2.2.2 : ℝ)) = y := by
  set res := blockCoeffs a₀ε₀ S; have hden := blockCoeffs_den_ne_zero a₀ε₀ S y hynz
  have hdet : ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) ≠ 0 := by
    rcases blockCoeffs_det hε₀ hS with h | h <;> rw [h] <;> norm_num
  have hmul : z * ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) = (res.1 : ℝ) + (res.2.1 : ℝ) * y :=
    (eq_div_iff hden).mp (hy_eq ▸ blockCoeffs_eval a₀ε₀ S y hynz)
  have hgz : (res.2.1 : ℝ) - z * (res.2.2.2 : ℝ) =
      ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) /
        ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) :=
    (eq_div_iff hden).mpr (by push_cast; linear_combination -(res.2.2.2 : ℝ) * hmul)
  have hne := hgz ▸ div_ne_zero hdet hden
  exact ⟨hne, (div_eq_iff hne).mpr (by linear_combination hmul)⟩

private lemma contDiffOn_brjunoPartialSum_via_invM (α : ℝ) {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)}
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    {W U : Set ℝ} (hNZ : ∀ y ∈ W, AlphaTailNonzero S y)
    (hPos : ∀ y ∈ W, ∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) y)
    (hOrb : ∀ y ∈ W, ∀ j ≤ S.length,
      alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y)
    (hU : ∀ z ∈ U, ∃ y ∈ W, alphaBlockAction a₀ε₀ S y = z) :
    ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum α z S.length) U := by
  set res := blockCoeffs a₀ε₀ S
  set invM : ℝ → ℝ := fun z ↦
    (z * (res.2.2.1 : ℝ) - (res.1 : ℝ)) / ((res.2.1 : ℝ) - z * (res.2.2.2 : ℝ))
  have hinv : ∀ z ∈ U, (res.2.1 : ℝ) - z * (res.2.2.2 : ℝ) ≠ 0 ∧
      invM z ∈ W ∧ alphaBlockAction a₀ε₀ S (invM z) = z := fun z hz ↦ by
    obtain ⟨y, hyW, hy_eq⟩ := hU z hz
    obtain ⟨hne, hmy⟩ := mobius_inv_props hε₀ hS (hNZ y hyW) hy_eq
    have hmy' : invM z = y := hmy; exact ⟨hne, hmy' ▸ hyW, by rw [hmy', hy_eq]⟩
  have hinv_cd : ContDiffOn ℝ ⊤ invM U :=
    ((contDiffOn_id.mul contDiffOn_const).sub contDiffOn_const).div
      (contDiffOn_const.sub (contDiffOn_id.mul contDiffOn_const)) fun z hz ↦ (hinv z hz).1
  exact ((contDiffOn_brjunoPartialSum_alphaBlockAction α a₀ε₀ S hNZ hPos hOrb).comp hinv_cd
    fun z hz ↦ (hinv z hz).2.1).congr fun z hz ↦ by
      dsimp only [Function.comp_def]; rw [(hinv z hz).2.2]

/-- Smoothness on open cylinder intervals (`\label{cilindri}` / Lemma 3.1,
`BCM.tex:462-477, 524-526`): for any $\alpha \in (0, 1]$ and rational $r \in \mathbb{Q}$, the two
cylinder branches around $r$ satisfy $C^\infty$ regularity of $B_\alpha^{(S.\mathrm{length})}$ both
in $y$-coordinates on $(0, \delta)$ and in $x$-coordinates on
`alphaBlockAction a₀ε₀ S '' Ioo 0 δ`. -/
theorem contDiffOn_brjunoPartialSum_rat_cylinder_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' : ℝ),
      0 < δ ∧ 0 < δ' ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ IsAdmissibleAlphaBlock α a₀ε₀' S' ∧
      ContDiffOn ℝ ⊤ (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀ S y) S.length)
        (Ioo 0 δ) ∧
      ContDiffOn ℝ ⊤ (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀' S' y) S'.length)
        (Ioo 0 δ') ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum α z S.length)
        (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum α z S'.length)
        (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') := by
  obtain ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', _, _, _, hδ, _, hδ', _, _, _, hε₀, hS, hε₀', hS', _, _,
    hadm, hadm', _, _, hnz, hnz', hpref, hpref', _, _, _, _, _, _, _⟩ :=
    exists_two_admissibleAlphaBlocks_of_rat_of_pos hα0 hα1 r
  exact ⟨a₀ε₀, a₀ε₀', S, S', δ, δ', hδ, hδ', hadm, hadm',
    contDiffOn_brjunoPartialSum_alphaBlockAction α a₀ε₀ S (fun y hy ↦ hnz y ⟨hy.1.le, hy.2⟩)
      (fun y hy j hj ↦ ((hpref y hy).2.2.2 j hj).2) (fun y hy j hj ↦ ((hpref y hy).2.2.2 j hj).1),
    contDiffOn_brjunoPartialSum_alphaBlockAction α a₀ε₀' S' (fun y hy ↦ hnz' y ⟨hy.1.le, hy.2⟩)
      (fun y hy j hj ↦ ((hpref' y hy).2.2.2 j hj).2)
      (fun y hy j hj ↦ ((hpref' y hy).2.2.2 j hj).1),
    contDiffOn_brjunoPartialSum_via_invM α hε₀ hS (W := Ioo 0 δ)
      (fun y hy ↦ hnz y ⟨hy.1.le, hy.2⟩) (fun y hy j hj ↦ ((hpref y hy).2.2.2 j hj).2)
      (fun y hy j hj ↦ ((hpref y hy).2.2.2 j hj).1) (by rintro z ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩),
    contDiffOn_brjunoPartialSum_via_invM α hε₀' hS' (W := Ioo 0 δ')
      (fun y hy ↦ hnz' y ⟨hy.1.le, hy.2⟩) (fun y hy j hj ↦ ((hpref' y hy).2.2.2 j hj).2)
      (fun y hy j hj ↦ ((hpref' y hy).2.2.2 j hj).1)
      (by rintro z ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩)⟩

/-- Smoothness on open cylinder intervals: for any $\alpha \in [1/2, 1]$ and rational
$r \in \mathbb{Q}$, the two cylinder branches around $r$ satisfy $C^\infty$ regularity of
$B_\alpha^{(S.\mathrm{length})}$ both in $y$-coordinates on $(0, \delta)$ and in $x$-coordinates
on `alphaBlockAction a₀ε₀ S '' Ioo 0 δ`. -/
theorem contDiffOn_brjunoPartialSum_rat_cylinder {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (r : ℚ) :
    ∃ (a₀ε₀ a₀ε₀' : ℤ × ℤ) (S S' : List (ℤ × ℤ)) (δ δ' : ℝ),
      0 < δ ∧ 0 < δ' ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ IsAdmissibleAlphaBlock α a₀ε₀' S' ∧
      ContDiffOn ℝ ⊤ (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀ S y) S.length)
        (Ioo 0 δ) ∧
      ContDiffOn ℝ ⊤ (fun y ↦ brjunoPartialSum α (alphaBlockAction a₀ε₀' S' y) S'.length)
        (Ioo 0 δ') ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum α z S.length)
        (alphaBlockAction a₀ε₀ S '' Ioo 0 δ) ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum α z S'.length)
        (alphaBlockAction a₀ε₀' S' '' Ioo 0 δ') :=
  contDiffOn_brjunoPartialSum_rat_cylinder_of_pos (by linarith) hα1 r

/-- Smoothness on open cylinder neighborhoods (Lemma 3.1, `BCM.tex:524-526`) for rational
$\alpha = q \in \mathbb{Q}$: every point `x ∈ alphaCylinder (q : ℝ) a₀ε₀ S` admits an open
neighborhood `U` whose irrational points lie in `alphaCylinder (q : ℝ) a₀ε₀ S` and on which
`B_q^{(S.length)}` is $C^\infty$. -/
theorem exists_open_contDiffOn_brjunoPartialSum_alphaCylinder (q : ℚ) (a₀ε₀ : ℤ × ℤ)
    (S : List (ℤ × ℤ)) {x : ℝ} (hx : x ∈ alphaCylinder (q : ℝ) a₀ε₀ S) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      (U ∩ {z | Irrational z} ⊆ alphaCylinder (q : ℝ) a₀ε₀ S) ∧
      ContDiffOn ℝ ⊤ (fun z ↦ brjunoPartialSum (q : ℝ) z S.length) U := by
  obtain ⟨hε₀, hS_signs, hx_eq, hy₀_nz, W, hW_open, hy₀W, _, hW_prop⟩ :=
    exists_open_prefix_nhds_of_rat_cylinder q hx
  set res := blockCoeffs a₀ε₀ S
  set g : ℝ → ℝ := fun z ↦ (res.2.1 : ℝ) - z * (res.2.2.2 : ℝ)
  set invM : ℝ → ℝ := fun z ↦ (z * (res.2.2.1 : ℝ) - (res.1 : ℝ)) / g z
  set U₀ : Set ℝ := {z : ℝ | g z ≠ 0}; set U : Set ℝ := U₀ ∩ invM ⁻¹' W
  have hg_cont : Continuous g := continuous_const.sub (continuous_id.mul continuous_const)
  have hinv_cont : ContinuousOn invM U₀ :=
    ((continuous_id.mul continuous_const).sub continuous_const).continuousOn.div
      hg_cont.continuousOn fun _ hz ↦ hz
  have hU_open : IsOpen U := hinv_cont.isOpen_inter_preimage (isOpen_ne.preimage hg_cont) hW_open
  obtain ⟨hgx_ne, hinv_x⟩ := mobius_inv_props hε₀ hS_signs hy₀_nz hx_eq.symm
  have hx_mem : x ∈ U := ⟨hgx_ne, by
    change invM x ∈ W; dsimp only [invM, g, res]; rw [hinv_x]; exact hy₀W⟩
  have hU_img : ∀ z ∈ U, ∃ y ∈ W, alphaBlockAction a₀ε₀ S y = z := by
    rintro z ⟨hgz_ne, hzW⟩; refine ⟨invM z, hzW, ?_⟩
    have hynz := (hW_prop (invM z) hzW).1; rw [blockCoeffs_eval a₀ε₀ S (invM z) hynz]
    have hinv_mul : invM z * g z = z * (res.2.2.1 : ℝ) - (res.1 : ℝ) := div_mul_cancel₀ _ hgz_ne
    exact (div_eq_iff (blockCoeffs_den_ne_zero a₀ε₀ S (invM z) hynz)).mpr
      (by dsimp only [g] at hinv_mul; linear_combination hinv_mul)
  have hU_sub : U ∩ {z | Irrational z} ⊆ alphaCylinder (q : ℝ) a₀ε₀ S := by
    rintro z ⟨hzU, hz_irr⟩; obtain ⟨y, hyW, rfl⟩ := hU_img z hzU
    have hp := hW_prop y hyW
    have hp2 := (blockPrefixProps_iff _ _ _ _).mp hp.2
    exact (mem_alphaCylinder_iff (q : ℝ) a₀ε₀ S _).mpr ⟨hz_irr, hp2.1, hp2.2.1⟩
  exact ⟨U, hU_open, hx_mem, hU_sub, contDiffOn_brjunoPartialSum_via_invM (q : ℝ) hε₀ hS_signs
    (fun y hy ↦ (hW_prop y hy).1)
    (fun y hy j hj ↦ (((blockPrefixProps_iff _ _ _ _).mp (hW_prop y hy).2).2.2.2 j hj).2)
    (fun y hy j hj ↦ (((blockPrefixProps_iff _ _ _ _).mp (hW_prop y hy).2).2.2.2 j hj).1)
    hU_img⟩

end CylinderSmoothness

end Papers.arxiv_2401_17679
