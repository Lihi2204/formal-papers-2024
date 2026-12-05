module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.PolygonQuant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Optimal Configurations, Off-Boundary Counterexample, and Quantization Coefficient on Polygons

Formalization of Lemma 5.2, Theorem 5.3,
Proposition 5.5, the off-boundary counterexample for $(m, n) = (3, 4)$, and
Theorem 5.6 of Biteng–Caguiat–Dominguez–Roychowdhury (`arXiv:2402.08036`,
Section 5) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08036.lemma315_side_counts_diff_le_one`: Lemma 5.2.
- `Papers.arxiv_2402_08036.theo21_side_counts_necessity`,
  `Papers.arxiv_2402_08036.theo21_side_counts_sufficiency`: Theorem 5.3.
- `Papers.arxiv_2402_08036.propMe23_boundary_distortion_mul`: Proposition 5.5.
- `Papers.arxiv_2402_08036.poly_offBoundary_counterexample_m3_n4`: off-boundary counterexample
  showing Eq. `(6)` fails for $m = 3, n = 4$ without boundary support.
- `Papers.arxiv_2402_08036.theo45_condQuantLim`,
  `Papers.arxiv_2402_08036.theo45_hasCondQuantCoeff`,
  `Papers.arxiv_2402_08036.theo45_condQuantCoeff`: Theorem 5.6, proving the
  unconditional $1$-dimensional conditional quantization coefficient $\frac{1}{3} m^2 \sin^2(\pi/m)$
  for all $m \ge 3$.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 702–785):
- Lemma 5.2: `lemma315_side_counts_diff_le_one`.
- Theorem 5.3: `theo21_side_counts_necessity`,
  `theo21_side_counts_sufficiency`.
- Proposition 5.5: `propMe23_boundary_distortion_mul`.
- Theorem 5.6 (`\label{theo45}`, `\eqref{eq46}`): `theo45_condQuantLim`,
  `theo45_hasCondQuantCoeff`, `theo45_condQuantCoeff`.

## Formalization Notes

In Section 5 (`arXiv:2402.08036`, Eq. `(6)`, lines 675–679), $n_1 + \cdots + n_m = n + m$ assumes
$\alpha_n \subseteq A_1 A_2 \cdots A_m$; `poly_offBoundary_counterexample_m3_n4` proves that for
$m = 3, n = 4$, inserting $(0, 0)$ yields distortion $1/6 < 3/16$. See
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

/-- Classical decidability of membership in side `i` of the regular `m`-gon. -/
noncomputable local instance instDecidablePredMemPolySideOptimal (m : ℕ) (i : Fin m) :
    DecidablePred (· ∈ polySide m i) :=
  Classical.decPred _

section Lemma52AndTheorem53

private lemma forall_update_ge {m : ℕ} {c : Fin m → ℕ} {k : ℕ} (hc : ∀ r, k ≤ c r) (a : Fin m)
    {v : ℕ} (hv : k ≤ v) (r : Fin m) : k ≤ Function.update c a v r := by
  by_cases hr : r = a
  · rwa [hr, Function.update_self]
  · rw [Function.update_of_ne hr]; exact hc r

private lemma nat_cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma card_filter_not_fin {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin m ↦ ¬p i).card = m - (Finset.univ.filter p).card := by
  have h := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin m)) p (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  change (Finset.univ.filter p).card + (Finset.univ.filter fun i : Fin m ↦ ¬p i).card = m at h
  omega

private lemma sum_erase_one {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin m → α) (a : Fin m) :
    ∑ r : Fin m, f r = f a + ∑ r ∈ Finset.univ.erase a, f r :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm

private lemma sum_erase_two {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin m → α) {a b : Fin m}
    (hab : a ≠ b) :
    ∑ r : Fin m, f r = f b + (f a + ∑ r ∈ (Finset.univ.erase b).erase a, f r) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b),
    ← Finset.add_sum_erase (Finset.univ.erase b) f
      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]

private lemma sum_erase_update_eq {m : ℕ} {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (c : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    ∑ r ∈ Finset.univ.erase i, f (Function.update c i v r) =
      ∑ r ∈ Finset.univ.erase i, f (c r) :=
  Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]

private lemma sum_update_succ_eq {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    ∑ r : Fin m, Function.update c i (c i + 1) r = (∑ r : Fin m, c r) + 1 := by
  rw [sum_erase_one (Function.update c i (c i + 1)) i, sum_erase_one c i, Function.update_self,
    sum_erase_update_eq (fun x ↦ x) c i (c i + 1)]; ring

private lemma inv_sq_step_strictMono {x y : ℕ} (hx : 1 ≤ x) (hxy : x + 2 ≤ y) :
    (1 : ℝ) / ((x : ℝ) + 1) ^ 2 + 1 / ((y : ℝ) - 1) ^ 2 < 1 / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2 := by
  have hxr : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyr : (x : ℝ) + 2 ≤ (y : ℝ) := by exact_mod_cast hxy
  have hpos1 : (0 : ℝ) < (x : ℝ) := by linarith
  have hpos2 : (0 : ℝ) < (x : ℝ) + 1 := by linarith
  have hpos3 : (0 : ℝ) < (y : ℝ) - 1 := by linarith
  have hpos4 : (0 : ℝ) < (y : ℝ) := by linarith
  rw [← sub_pos]
  have hrew : (1 : ℝ) / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2 -
      (1 / ((x : ℝ) + 1) ^ 2 + 1 / ((y : ℝ) - 1) ^ 2) =
      ((2 * (x : ℝ) + 1) * (((y : ℝ) - 1) ^ 2 * (y : ℝ) ^ 2) -
        (2 * (y : ℝ) - 1) * ((x : ℝ) ^ 2 * ((x : ℝ) + 1) ^ 2)) /
        (((x : ℝ) ^ 2 * ((x : ℝ) + 1) ^ 2) * (((y : ℝ) - 1) ^ 2 * (y : ℝ) ^ 2)) := by
    field_simp [hpos1.ne', hpos2.ne', hpos3.ne', hpos4.ne']; ring
  rw [hrew]; refine div_pos ?_
    (mul_pos (mul_pos (sq_pos_of_pos hpos1) (sq_pos_of_pos hpos2))
      (mul_pos (sq_pos_of_pos hpos3) (sq_pos_of_pos hpos4)))
  set d : ℝ := (y : ℝ) - (x : ℝ) - 2; have hd : 0 ≤ d := by dsimp [d]; linarith
  rw [show (y : ℝ) = (x : ℝ) + 2 + d by dsimp [d]; ring]
  have hpoly : (2 * (x : ℝ) + 1) * (((x : ℝ) + 2 + d - 1) ^ 2 * ((x : ℝ) + 2 + d) ^ 2) -
      (2 * ((x : ℝ) + 2 + d) - 1) * ((x : ℝ) ^ 2 * ((x : ℝ) + 1) ^ 2) =
      (6 * (x : ℝ) ^ 4 + 24 * (x : ℝ) ^ 3 + 34 * (x : ℝ) ^ 2 + 20 * (x : ℝ) + 4) +
      d * (6 * (x : ℝ) ^ 4 + 36 * (x : ℝ) ^ 3 + 68 * (x : ℝ) ^ 2 + 50 * (x : ℝ) + 12) +
      d ^ 2 * (2 * (x : ℝ) + 1) * (6 * (x : ℝ) ^ 2 + 18 * (x : ℝ) + 13) +
      d ^ 3 * (2 * (x : ℝ) + 1) * (4 * (x : ℝ) + 6) + d ^ 4 * (2 * (x : ℝ) + 1) := by ring
  rw [hpoly]; positivity

private lemma polyDistortion_swap_strictMono {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℕ)
    (hc : ∀ r, 2 ≤ c r) {a b : Fin m} (hab : c a + 2 ≤ c b) :
    let c' := Function.update (Function.update c a (c a + 1)) b (c b - 1)
    (∀ r, 2 ≤ c' r) ∧ ∑ r, c' r = ∑ r, c r ∧ ∑ r, c' r ^ 2 < ∑ r, c r ^ 2 ∧
      polyDistortion m c' < polyDistortion m c := by
  dsimp only; have hab_ne : a ≠ b := by rintro rfl; omega
  let c' := Function.update (Function.update c a (c a + 1)) b (c b - 1)
  have hc'2 : ∀ r, 2 ≤ c' r := forall_update_ge
    (forall_update_ge hc a (by have := hc a; omega)) b (by have := hc a; omega)
  have hrest_eq : ∀ r ∈ (Finset.univ.erase b).erase a, c' r = c r := fun r hr ↦ by
    simp [c', Function.update_of_ne, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
      (Finset.mem_erase.mp hr).1]
  have hb_v : c' b = c b - 1 := Function.update_self _ _ _
  have ha_v : c' a = c a + 1 := by simp [c', Function.update_of_ne hab_ne, Function.update_self]
  have hsum_eq : ∑ r, c' r = ∑ r, c r := by
    have hrest_sum : ∑ r ∈ (Finset.univ.erase b).erase a, c' r =
        ∑ r ∈ (Finset.univ.erase b).erase a, c r := Finset.sum_congr rfl hrest_eq
    rw [sum_erase_two c' hab_ne, sum_erase_two c hab_ne, hrest_sum, hb_v, ha_v]
    have hb2 := hc b; omega
  have hsq_lt : ∑ r, c' r ^ 2 < ∑ r, c r ^ 2 := by
    rw [sum_erase_two (fun r ↦ c' r ^ 2) hab_ne, sum_erase_two (fun r ↦ c r ^ 2) hab_ne,
      Finset.sum_congr rfl fun r hr ↦ by rw [hrest_eq r hr], hb_v, ha_v]
    have hb2 := hc b; suffices h2 : (c b - 1) ^ 2 + (c a + 1) ^ 2 < c b ^ 2 + c a ^ 2 by omega
    zify [show 1 ≤ c b by omega]; nlinarith [show (c a : ℤ) + 2 ≤ (c b : ℤ) by exact_mod_cast hab]
  have hdist_lt : polyDistortion m c' < polyDistortion m c := by
    rw [polyDistortion_def, polyDistortion_def, sum_erase_two _ hab_ne, sum_erase_two _ hab_ne,
      Finset.sum_congr rfl fun r hr ↦ by rw [hrest_eq r hr]]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hs_pos : 0 < Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ)) := by
      have := sin_pi_div_pos hm; positivity
    have hstep := inv_sq_step_strictMono (x := c a - 1) (y := c b - 1)
      (by have := hc a; omega) (by have := hc a; omega)
    have hca0 : ((c a : ℝ) - 1) = ((c a - 1 : ℕ) : ℝ) :=
      (nat_cast_sub_one (by have := hc a; omega)).symm
    have hcb0 : ((c b : ℝ) - 1) = ((c b - 1 : ℕ) : ℝ) :=
      (nat_cast_sub_one (by have := hc b; omega)).symm
    have hmul := mul_lt_mul_of_pos_left hstep hs_pos
    rw [show ((c' a : ℝ) - 1) = ((c a - 1 : ℕ) : ℝ) + 1 by
      rw [ha_v, Nat.cast_add, Nat.cast_one, ← hca0]; ring,
      show ((c' b : ℝ) - 1) = ((c b - 1 : ℕ) : ℝ) - 1 by rw [hb_v, ← hcb0], hca0, hcb0]
    have hrew : ∀ u v : ℝ, Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ)) * (1 / u ^ 2 + 1 / v ^ 2) =
        Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * u ^ 2) +
        Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * v ^ 2) := fun u v ↦ by field_simp [hm_pos.ne']
    rw [hrew, hrew] at hmul; linarith
  exact ⟨hc'2, hsum_eq, hsq_lt, hdist_lt⟩

/-- Lemma 5.2: for any boundary-supported conditional optimal $n$-point
set $\gamma$ ($m \ge 4$, $n \ge m$), the side counts $n_i = \mathrm{card}(\gamma \cap A_i A_{i+1})$
differ by at most $1$ across any two sides $i, j$. -/
theorem lemma315_side_counts_diff_le_one {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hopt : IsBoundaryCondOptimalSet m n γ)
    (i j : Fin m) :
    Int.natAbs (((γ.filter (· ∈ polySide m i)).card : ℤ) -
      ((γ.filter (· ∈ polySide m j)).card : ℤ)) ≤ 1 := by
  have hm3 : 3 ≤ m := by omega
  rcases prop01_side_zero_eq_and_distortion hm hmn hopt with ⟨hc2, hsum, _, _, _, _, hdist_eq⟩
  rw [isBoundaryCondOptimalSet_iff] at hopt
  rcases hopt with ⟨hβ, hsub, hcard, hmin, _⟩
  set counts : Fin m → ℕ := fun r ↦ (γ.filter (· ∈ polySide m r)).card
  by_contra hgt; push Not at hgt
  change 1 < Int.natAbs ((counts i : ℤ) - (counts j : ℤ)) at hgt
  suffices h_imp : ∀ (a b : Fin m), counts a + 2 ≤ counts b → False by
    rcases (by omega : counts i + 2 ≤ counts j ∨ counts j + 2 ≤ counts i) with h | h
    · exact h_imp i j h
    · exact h_imp j i h
  intro a b hab
  obtain ⟨hc'2, hsum', _, hdist_lt⟩ := polyDistortion_swap_strictMono hm3 counts hc2 hab
  let counts' := Function.update (Function.update counts a (counts a + 1)) b (counts b - 1)
  let γ' := polyCodebook m counts'
  have hcard' : γ'.card ≤ n := by
    rw [card_polyCodebook hm3 hc'2, hsum', hsum]; omega
  have hopt_le := hmin γ' (polyBeta_subset_polyCodebook hm3 fun r ↦ Nat.le_of_succ_le (hc'2 r))
    (polyCodebook_subset_polyBoundary hm3 hc'2) hcard'
  rw [hdist_eq, distortion_polyCodebook hm hc'2] at hopt_le; linarith

private lemma balanced_side_counts_structure {m k l : ℕ} (hm : 3 ≤ m) (hl : l < m)
    {c : Fin m → ℕ} (hsum : ∑ i : Fin m, c i = m * (k + 1) + l)
    (hdiff : ∀ i j : Fin m, Int.natAbs ((c i : ℤ) - (c j : ℤ)) ≤ 1) :
    (∀ i : Fin m, k + 1 ≤ c i ∧ c i ≤ k + 2) ∧
    (Finset.univ.filter (fun i : Fin m ↦ c i = k + 2)).card = l ∧
    (∀ i ∉ Finset.univ.filter (fun i : Fin m ↦ c i = k + 2), c i = k + 1) := by
  have hm_split : m * (k + 1) = (k + 1) + (m - 1) * (k + 1) := by
    cases m with | zero => omega | succ m' => simp [Nat.succ_mul]; ring
  have hbounds : ∀ i : Fin m, k + 1 ≤ c i ∧ c i ≤ k + 2 := by
    intro i; constructor
    · by_contra hlt_k; push Not at hlt_k
      have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
      have her : ∑ j ∈ Finset.univ.erase i, c j ≤ (m - 1) * (k + 1) := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using
          Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ ↦
            (by have := hdiff j i; omega : c j ≤ k + 1)
      omega
    · by_contra hgt_k; push Not at hgt_k; have hge_sum : m * (k + 2) ≤ ∑ j : Fin m, c j := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
          (by have := hdiff j i; omega : k + 2 ≤ c j)
      have : m * (k + 1) + m ≤ m * (k + 2) := by nlinarith
      omega
  set S := Finset.univ.filter (fun i : Fin m ↦ c i = k + 2)
  have hnotS : ∀ i ∉ S, c i = k + 1 := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; have := hbounds i; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ c i = k + 2) c
  have hS_sum : ∑ i ∈ S, c i = S.card * (k + 2) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
  have hSc_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬c i = k + 2), c i =
      (m - S.card) * (k + 1) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hnotS i (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)),
      Finset.sum_const, smul_eq_mul, card_filter_not_fin (fun i : Fin m ↦ c i = k + 2)]
  have hS_le : S.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hSc_mul : (m - S.card) * (k + 1) + S.card * (k + 1) = m * (k + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS_le]
  have hS_mul : S.card * (k + 2) = S.card * (k + 1) + S.card := by ring
  rw [hS_sum, hSc_sum] at hsplit; exact ⟨hbounds, by omega, hnotS⟩

/-- Theorem 5.3 necessity: for $n = m k + \ell$ with $0 \le \ell < m$ and
$m \ge 4$, any boundary-supported conditional optimal $n$-point set $\gamma$ has cardinality $n$
and side counts $k + 2$ on $\ell$ sides and $k + 1$ on the remaining $m - \ell$ sides. -/
theorem theo21_side_counts_necessity {m n k l : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n)
    (hn : n = m * k + l) (hl : l < m)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hopt : IsBoundaryCondOptimalSet m n γ) :
    γ.card = n ∧
    (l = 0 → ∀ i : Fin m, (γ.filter (· ∈ polySide m i)).card = k + 1) ∧
    (1 ≤ l →
      let S := Finset.univ.filter (fun i : Fin m ↦ (γ.filter (· ∈ polySide m i)).card = k + 2)
      S.card = l ∧ ∀ i ∉ S, (γ.filter (· ∈ polySide m i)).card = k + 1) := by
  have hm3 : 3 ≤ m := by omega
  rcases prop01_side_zero_eq_and_distortion hm hmn hopt with ⟨hc2, hsum, _, _, _, _, hdist_eq⟩
  rcases (isBoundaryCondOptimalSet_iff m n γ).mp hopt with ⟨hβ, hsub, hcard, hmin, _⟩
  set counts : Fin m → ℕ := fun i ↦ (γ.filter (· ∈ polySide m i)).card
  have hcard_eq : γ.card = n := by
    by_contra hne; have hlt : γ.card < n := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let counts' : Fin m → ℕ := Function.update counts i0 (counts i0 + 1)
    have hc'2 : ∀ r : Fin m, 2 ≤ counts' r :=
      forall_update_ge hc2 i0 (by have := hc2 i0; omega)
    have hcard' : (polyCodebook m counts').card ≤ n := by
      rw [card_polyCodebook hm3 hc'2, sum_update_succ_eq counts i0, hsum]; omega
    have hle := hmin (polyCodebook m counts')
      (polyBeta_subset_polyCodebook hm3 fun r ↦ by have := hc'2 r; omega)
      (polyCodebook_subset_polyBoundary hm3 hc'2) hcard'
    rw [hdist_eq, distortion_polyCodebook hm hc'2, polyDistortion_def, polyDistortion_def,
      sum_erase_one _ i0, sum_erase_one _ i0,
      sum_erase_update_eq
        (fun x : ℕ ↦ Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((x : ℝ) - 1) ^ 2))
        counts i0 (counts i0 + 1)] at hle
    simp only [counts', Function.update_self, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right] at hle
    have hc0 : (1 : ℝ) ≤ (counts i0 : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (counts i0 : ℝ) := by exact_mod_cast hc2 i0
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlt_term := div_lt_div_of_pos_left (sq_pos_of_pos (sin_pi_div_pos hm3))
      (by positivity : 0 < 3 * (m : ℝ) * ((counts i0 : ℝ) - 1) ^ 2)
      (by nlinarith : 3 * (m : ℝ) * ((counts i0 : ℝ) - 1) ^ 2 < 3 * (m : ℝ) * (counts i0 : ℝ) ^ 2)
    linarith
  have hdiff := lemma315_side_counts_diff_le_one hm hmn hopt
  have hsum_target : ∑ i : Fin m, counts i = m * (k + 1) + l := by
    have h1 : Finset.univ.sum counts = γ.card + m := hsum; rw [h1, hcard_eq, hn]; ring
  obtain ⟨_, hScard, hnotS⟩ := balanced_side_counts_structure hm3 hl hsum_target hdiff
  refine ⟨hcard_eq, fun hl0 i ↦ hnotS i (fun hi ↦ ?_), fun _ ↦ ⟨hScard, hnotS⟩⟩
  have := Finset.card_pos.mpr ⟨i, hi⟩; omega

private lemma polyDistortion_eq_of_balanced {m k l : ℕ} (hm : 3 ≤ m) (hl : l < m)
    {c : Fin m → ℕ} (hsum : ∑ i : Fin m, c i = m * (k + 1) + l)
    (hdiff : ∀ i j : Fin m, Int.natAbs ((c i : ℤ) - (c j : ℤ)) ≤ 1) :
    polyDistortion m c =
      (l : ℝ) * (Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) ^ 2)) +
      ((m - l : ℕ) : ℝ) *
        (Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ^ 2)) := by
  obtain ⟨_, hS_c, hnotS⟩ := balanced_side_counts_structure hm hl hsum hdiff
  rw [polyDistortion_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ c i = k + 2)]
  have hSc_c : (Finset.univ.filter (fun i : Fin m ↦ ¬c i = k + 2)).card = m - l := by
    rw [card_filter_not_fin (fun i : Fin m ↦ c i = k + 2), hS_c]
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, hS_c, Finset.sum_congr rfl (fun i hi ↦ by
      rw [hnotS i (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)]),
    Finset.sum_const, nsmul_eq_mul, hSc_c]

private lemma polyDistortion_balanced_le {m k l : ℕ} (hm : 3 ≤ m) (hl : l < m)
    {c₁ c₂ : Fin m → ℕ} (_h2₁ : ∀ i, 2 ≤ c₁ i) (h2₂ : ∀ i, 2 ≤ c₂ i)
    (hsum₁ : ∑ i : Fin m, c₁ i = m * (k + 1) + l)
    (hb₁ : ∀ i : Fin m, k + 1 ≤ c₁ i ∧ c₁ i ≤ k + 2)
    (hsum_le : ∑ i : Fin m, c₂ i ≤ ∑ i : Fin m, c₁ i) :
    polyDistortion m c₁ ≤ polyDistortion m c₂ := by
  generalize hd : (∑ i, c₁ i) - (∑ i, c₂ i) = d; induction d generalizing c₂ with
  | zero =>
    suffices h_main : ∀ (W : ℕ) (c : Fin m → ℕ), ∑ i : Fin m, c i ^ 2 = W →
        (∀ i, 2 ≤ c i) → ∑ i, c i = ∑ i, c₁ i → polyDistortion m c₁ ≤ polyDistortion m c from
      h_main _ c₂ rfl h2₂ (by omega)
    intro W; induction W using Nat.strong_induction_on with
    | ind W ih =>
      intro c hc_sq hc2 hc_sum
      by_cases hdiff : ∀ i j : Fin m, Int.natAbs ((c i : ℤ) - (c j : ℤ)) ≤ 1
      · rw [polyDistortion_eq_of_balanced hm hl hsum₁
            (fun i j ↦ by have := hb₁ i; have := hb₁ j; omega),
          polyDistortion_eq_of_balanced hm hl (hc_sum.trans hsum₁) hdiff]
      · push Not at hdiff; obtain ⟨i, j, hij⟩ := hdiff
        have hpair : ∃ a b : Fin m, c a + 2 ≤ c b := by
          by_cases h1 : c i + 2 ≤ c j
          · exact ⟨i, j, h1⟩
          · exact ⟨j, i, by omega⟩
        obtain ⟨a, b, hab⟩ := hpair
        obtain ⟨hc'2, hsum', hsq_lt, hdist_lt⟩ := polyDistortion_swap_strictMono hm c hc2 hab
        let c' := Function.update (Function.update c a (c a + 1)) b (c b - 1)
        exact le_trans (ih _ (hc_sq ▸ hsq_lt) c' rfl hc'2 (hsum'.trans hc_sum)) hdist_lt.le
  | succ d ih =>
    have hex : ∃ i : Fin m, c₂ i < c₁ i := by
      by_contra hno; push Not at hno
      have : ∑ i, c₁ i ≤ ∑ i, c₂ i := Finset.sum_le_sum fun i _ ↦ hno i; omega
    obtain ⟨i₀, hi₀⟩ := hex; let c₂' := Function.update c₂ i₀ (c₂ i₀ + 1)
    have hc₂'2 : ∀ r, 2 ≤ c₂' r := forall_update_ge h2₂ i₀ (by have := h2₂ i₀; omega)
    have hsum_c₂' : ∑ r, c₂' r = (∑ r, c₂ r) + 1 := sum_update_succ_eq c₂ i₀
    have hmono : polyDistortion m c₂' ≤ polyDistortion m c₂ := by
      rw [polyDistortion_def, polyDistortion_def, sum_erase_one _ i₀, sum_erase_one _ i₀,
        sum_erase_update_eq
          (fun x : ℕ ↦ Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((x : ℝ) - 1) ^ 2))
          c₂ i₀ (c₂ i₀ + 1)]
      simp only [c₂', Function.update_self, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hc0 : (1 : ℝ) ≤ (c₂ i₀ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (c₂ i₀ : ℝ) := by exact_mod_cast h2₂ i₀
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hterm := div_le_div_of_nonneg_left (sq_nonneg (Real.sin (Real.pi / m)))
        (by positivity : 0 < 3 * (m : ℝ) * ((c₂ i₀ : ℝ) - 1) ^ 2)
        (by nlinarith : 3 * (m : ℝ) * ((c₂ i₀ : ℝ) - 1) ^ 2 ≤ 3 * (m : ℝ) * (c₂ i₀ : ℝ) ^ 2)
      exact add_le_add_left hterm _
    exact le_trans (ih (c₂ := c₂') hc₂'2 (by omega) (by omega)) hmono

/-- Theorem 5.3 sufficiency: for any $m \ge 3$, $n = m k + \ell$ ($k \ge 1$,
$0 \le \ell < m$), and any $\ell$-element subset $S \subseteq \mathrm{Fin}\,m$, the balanced grid
codebook `polyCodebook m counts` with `counts i = k + 2` on $S$ and `k + 1` outside $S$ has
cardinality $n$, distortion `polyDistortion m counts`, and is boundary-supported conditionally
optimal whenever $m \ge 4$. -/
theorem theo21_side_counts_sufficiency {m n k l : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (hn : n = m * k + l) (hl : l < m) (S : Finset (Fin m)) (hS : S.card = l) :
    let counts : Fin m → ℕ := fun i ↦ if i ∈ S then k + 2 else k + 1
    let γ := polyCodebook m counts; γ.card = n ∧
    polyBeta m ⊆ γ ∧
    (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m ∧
    distortion (polyMeasure m) γ = polyDistortion m counts ∧
    (4 ≤ m → IsBoundaryCondOptimalSet m n γ) := by
  dsimp only; set counts : Fin m → ℕ := fun i ↦ if i ∈ S then k + 2 else k + 1
  set γ := polyCodebook m counts
  have hbal : ∀ i : Fin m, k + 1 ≤ counts i ∧ counts i ≤ k + 2 := by
    intro i; dsimp [counts]; split_ifs <;> omega
  have hc2 : ∀ i : Fin m, 2 ≤ counts i := fun i ↦ by have := (hbal i).1; omega
  have hsum_counts : ∑ i : Fin m, counts i = m * (k + 1) + l := by
    have hsplit : ∑ i : Fin m, counts i = (∑ _ ∈ Finset.univ.filter (· ∈ S), (k + 2)) +
        (∑ _ ∈ Finset.univ.filter (· ∉ S), (k + 1)) := by dsimp [counts]; rw [Finset.sum_ite]
    have hSc_c := card_filter_not_fin (· ∈ S); simp only [Finset.filter_univ_mem, hS] at hSc_c
    simp only [Finset.sum_const, Finset.filter_univ_mem, hS, hSc_c, smul_eq_mul] at hsplit
    have hsub : (m - l) * (k + 1) + l * (k + 1) = m * (k + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hl.le]
    have h2 : l * (k + 2) = l * (k + 1) + l := by ring
    omega
  have hcard_γ : γ.card = n := by
    have hm_mul : m * (k + 1) = m * k + m := by ring
    rw [card_polyCodebook hm hc2, hsum_counts, hn]; omega
  have hβ_γ : polyBeta m ⊆ γ := polyBeta_subset_polyCodebook hm fun i ↦ by have := hc2 i; omega
  have hsub_γ : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m :=
    polyCodebook_subset_polyBoundary hm hc2
  have hdist_γ : distortion (polyMeasure m) γ = polyDistortion m counts :=
    distortion_polyCodebook_balanced hm hk hbal
  refine ⟨hcard_γ, hβ_γ, hsub_γ, hdist_γ, fun hm4 ↦ ?_⟩
  rw [isBoundaryCondOptimalSet_iff]
  refine ⟨hβ_γ, hsub_γ, hcard_γ.le, ?_, ?_⟩
  · intro γ' hβ' hsub' hcard'
    rw [hdist_γ, distortion_polyMeasure_eq_polySideDistortionSum hm4 hβ' hsub',
      polySideDistortionSum_def]
    set counts' : Fin m → ℕ := fun i ↦ (γ'.filter (· ∈ polySide m i)).card
    have hc'2 : ∀ i : Fin m, 2 ≤ counts' i := fun i ↦ side_filter_card_ge_two hm hβ' i
    have hside_lb : polyDistortion m counts' ≤ ∑ i : Fin m,
          setDistortion (polyMeasure m) (γ'.filter (· ∈ polySide m i)) (polySide m i) := by
      rw [polyDistortion_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (setDistortion_polySide_ge_and_eq_iff hm i (mem_filter_polySide_left hβ' i)
        (mem_filter_polySide_right hβ' i) (fun p hp ↦ (Finset.mem_filter.mp hp).2) (hc'2 i) rfl).1
    have hsum' : ∑ i : Fin m, counts' i ≤ ∑ i : Fin m, counts i := by
      have h1 := sum_card_filter_polySide_eq hm hβ' hsub'
      have hm_mul : m * (k + 1) = m * k + m := by ring
      dsimp [counts']; rw [h1, hsum_counts]; omega
    exact le_trans (polyDistortion_balanced_le hm hl hc2 hc'2 hsum_counts hbal hsum') hside_lb
  · intro b hb; simp only [polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hb
    obtain ⟨i, rfl⟩ := hb; set s : ℝ := Real.sin (Real.pi / m)
    have hs : 0 < s := sin_pi_div_pos hm
    have hci_ge1 : (1 : ℝ) ≤ (counts i : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (counts i : ℝ) := by exact_mod_cast hc2 i
      linarith
    have hci1 : (0 : ℝ) < (counts i : ℝ) - 1 := by linarith
    set δ : ℝ := s / ((counts i : ℝ) - 1); have hδ_pos : 0 < δ := div_pos hs hci1
    have hδ_le : δ ≤ s := div_le_self hs.le hci_ge1
    have hsub_vor : (polySideIsom m i '' Set.Ioo (-s) (-s + δ)) ⊆
        voronoiRegion γ (polyVertex m i) := by
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [mem_voronoiRegion_iff_sq (hβ_γ (polyVertex_mem_polyBeta m i)) (polySideIsom m i u)]
      refine le_antisymm ?_ (minSqDist_le (hβ_γ (polyVertex_mem_polyBeta m i)) _)
      have hγ_ne : γ.Nonempty := ⟨polyVertex m i, hβ_γ (polyVertex_mem_polyBeta m i)⟩
      rw [minSqDist_of_nonempty hγ_ne, Finset.le_inf'_iff hγ_ne]; intro q hq
      have hp_mem : polySideIsom m i u ∈ polySide m i := by
        rw [polySide_eq_image_polySideIsom hm i]; exact ⟨u, ⟨hu1.le, by linarith⟩, rfl⟩
      rw [sq_dist_polySideIsom_left hm i u]; dsimp [γ] at hq
      rw [polyCodebook_def, Finset.mem_biUnion] at hq; obtain ⟨j, _, hqj⟩ := hq
      by_cases hji : j = i
      · rw [hji, polySideGrid_def, Finset.mem_image] at hqj; obtain ⟨v, hv, rfl⟩ := hqj
        rw [gridBothSet_def, Finset.mem_image] at hv; obtain ⟨r, _, rfl⟩ := hv
        rw [(isometry_polySideIsom m i).dist_eq, Real.dist_eq, sq_abs]; by_cases hr0 : r.1 = 0
        · simp [gridBoth_def, hr0]
        · have hv_ge : -s + 2 * δ ≤ gridBoth (-s) s (counts i) r := by
            simp only [gridBoth_def, δ]
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
            have hdiv : 2 * s / ((counts i : ℝ) - 1) ≤ 2 * (r : ℝ) * s / ((counts i : ℝ) - 1) :=
              div_le_div_of_nonneg_right (by nlinarith) hci1.le
            have hring1 : 2 * (s / ((counts i : ℝ) - 1)) = 2 * s / ((counts i : ℝ) - 1) := by ring
            have hring2 : (r : ℝ) / ((counts i : ℝ) - 1) * (s - -s) =
                2 * (r : ℝ) * s / ((counts i : ℝ) - 1) := by ring
            linarith
          nlinarith
      · have hsep := four_le_side_separation hm4 hji hp_mem
          (polySideGrid_subset_polySide hm j (hc2 j) hqj)
        have hmin_eq : minSqDist ({polyVertex m i,
            polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩} : Finset (EuclideanSpace ℝ (Fin 2)))
            (polySideIsom m i u) = (u + s) ^ 2 := by
          simp only [minSqDist_of_nonempty, Finset.insert_nonempty, Finset.singleton_nonempty,
            Finset.inf'_insert, Finset.inf'_singleton]
          change min (dist (polySideIsom m i u) (polyVertex m i) ^ 2) (dist (polySideIsom m i u)
              (polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩) ^ 2) = (u + s) ^ 2
          rw [sq_dist_polySideIsom_left hm i u, sq_dist_polySideIsom_right hm i u]
          exact min_eq_left (by nlinarith)
        rw [← hmin_eq]; exact hsep
    exact lt_of_lt_of_le (polyMeasure_Ioo_side_pos hm i le_rfl (by linarith) (by linarith))
      (measure_mono hsub_vor)

end Lemma52AndTheorem53

section Proposition55

/-- Proposition 5.5: for $n = m k$ ($k \ge 1$), the boundary-supported
conditional optimal distortion equals $\frac{1}{3 k^2} \sin^2(\pi / m)$. -/
theorem propMe23_boundary_distortion_mul {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hopt : IsBoundaryCondOptimalSet m (m * k) γ) :
    distortion (polyMeasure m) γ = Real.sin (Real.pi / m) ^ 2 / (3 * (k : ℝ) ^ 2) := by
  have hmn : m ≤ m * k := Nat.le_mul_of_pos_right m (by omega)
  have hp01 := prop01_side_zero_eq_and_distortion hm hmn hopt
  have hnec := theo21_side_counts_necessity hm hmn (by ring : m * k = m * k + 0) (by omega) hopt
  rcases hp01 with ⟨_, _, _, _, _, _, hdist_eq⟩
  rw [hdist_eq, polyDistortion_def]; simp_rw [hnec.2.1 rfl]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  field_simp [hm_pos.ne', hk_pos.ne']

end Proposition55

section OffBoundaryCounterexample

private lemma integral_split_two {f : ℝ → ℝ} {a c b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ u in a..b, f u = (∫ u in a..c, f u) + ∫ u in c..b, f u :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩))))
    (hf.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩))
      Set.right_mem_uIcc))).symm

private lemma integral_sub_le_of_nonneg {f : ℝ → ℝ} {a x y b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hnn : ∀ u ∈ Set.Icc a b, 0 ≤ f u) :
    ∫ u in x..y, f u ≤ ∫ u in a..b, f u := by
  rw [integral_split_two hf hax (le_trans hxy hyb),
    integral_split_two (hf.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hax, le_trans hxy hyb⟩)) Set.right_mem_uIcc)) hxy hyb]
  have hnn1 : 0 ≤ ∫ u in a..x, f u :=
    intervalIntegral.integral_nonneg hax fun u hu ↦ hnn u ⟨hu.1, le_trans hu.2 (le_trans hxy hyb)⟩
  have hnn2 : 0 ≤ ∫ u in y..b, f u :=
    intervalIntegral.integral_nonneg hyb fun u hu ↦ hnn u ⟨le_trans (le_trans hax hxy) hu.1, hu.2⟩
  linarith

private lemma min_three_quads_left {s u : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 3 / 4)
    (_hu1 : -s ≤ u) (hu2 : u ≤ -s / 3) :
    min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) = (u + s) ^ 2 := by
  have h1 : (u + s) ^ 2 ≤ u ^ 2 + 1 / 4 := by
    have hprod := mul_nonpos_of_nonpos_of_nonneg (show u + s / 3 ≤ 0 by linarith) hs.le
    nlinarith [hs2]
  have h2 : (u + s) ^ 2 ≤ (u - s) ^ 2 := by
    have hprod := mul_nonpos_of_nonpos_of_nonneg (show u ≤ 0 by linarith) hs.le
    nlinarith
  rw [min_eq_left h2, min_eq_right h1]

private lemma min_three_quads_mid {s u : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 3 / 4)
    (hu1 : -s / 3 ≤ u) (hu2 : u ≤ s / 3) :
    min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) = u ^ 2 + 1 / 4 := by
  have h1 : u ^ 2 + 1 / 4 ≤ (u + s) ^ 2 := by
    have hprod := mul_nonneg (show 0 ≤ u + s / 3 by linarith) hs.le
    nlinarith [hs2]
  have h2 : u ^ 2 + 1 / 4 ≤ (u - s) ^ 2 := by
    have hprod := mul_nonpos_of_nonpos_of_nonneg (show u - s / 3 ≤ 0 by linarith) hs.le
    nlinarith [hs2]
  exact min_eq_left (le_min h1 h2)

private lemma min_three_quads_right {s u : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 3 / 4)
    (hu1 : s / 3 ≤ u) (_hu2 : u ≤ s) :
    min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) = (u - s) ^ 2 := by
  have h1 : (u - s) ^ 2 ≤ u ^ 2 + 1 / 4 := by
    have hprod := mul_nonneg (show 0 ≤ u - s / 3 by linarith) hs.le
    nlinarith [hs2]
  have h2 : (u - s) ^ 2 ≤ (u + s) ^ 2 := by
    have hprod := mul_nonneg (show 0 ≤ u by linarith) hs.le
    nlinarith
  rw [min_eq_right h2, min_eq_right h1]

private lemma integral_min_three_quads {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 3 / 4) :
    ∫ u in (-s)..s, min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) = s / 3 := by
  let f : ℝ → ℝ := fun u ↦ min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2))
  have hf_int : IntervalIntegrable f volume (-s) s :=
    (Continuous.min (by fun_prop)
      (Continuous.min (by fun_prop) (by fun_prop))).intervalIntegrable _ _
  have hs_split1 := integral_split_two hf_int (by linarith : -s ≤ -s / 3) (by linarith)
  have hs_split2 := integral_split_two
    (hf_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc))
    (by linarith : -s / 3 ≤ s / 3) (by linarith)
  have hi1 : ∫ u in (-s)..(-s / 3), f u = ∫ u in (-s)..(-s / 3), (u + s) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le (by linarith)] at hu
    exact min_three_quads_left hs hs2 hu.1 hu.2
  have hi2 : ∫ u in (-s / 3)..(s / 3), f u = ∫ u in (-s / 3)..(s / 3), (u ^ 2 + 1 / 4) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le (by linarith)] at hu
    exact min_three_quads_mid hs hs2 hu.1 hu.2
  have hi3 : ∫ u in (s / 3)..s, f u = ∫ u in (s / 3)..s, (u - s) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le (by linarith)] at hu
    exact min_three_quads_right hs hs2 hu.1 hu.2
  have hv1 : ∫ u in (-s)..(-s / 3), (u + s) ^ 2 = 8 * s ^ 3 / 81 := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ x ^ 2) s (a := -s) (b := -s / 3)
    simp only [neg_add_cancel] at hcomp; rw [hcomp, integral_pow]; ring
  have hv2 : ∫ u in (-s / 3)..(s / 3), (u ^ 2 + 1 / 4) = 2 * s ^ 3 / 81 + s / 6 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).intervalIntegrable _ _)
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ)).intervalIntegrable _ _),
      integral_pow, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hv3 : ∫ u in (s / 3)..s, (u - s) ^ 2 = 8 * s ^ 3 / 81 := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ x ^ 2) s (a := s / 3) (b := s)
    simp only [sub_self] at hcomp; rw [hcomp, integral_pow]; ring
  change ∫ u in (-s)..s, f u = s / 3; rw [hs_split1, hs_split2, hi1, hi2, hi3, hv1, hv2, hv3]
  linear_combination (2 / 9 * s) * hs2

private lemma sin_pi_div_three_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Off-boundary counterexample for $m = 3, n = 4$: for the equilateral triangle ($m = 3$),
inserting the circumcenter $(0, 0)$ into $\beta$ yields a $4$-point codebook
$\gamma_0 = \beta \cup \{(0, 0)\}$ with positive Voronoi measure on every vertex and distortion
$1/6 < 3/16 < 1/4 = \sin^2(\pi/3)/3$, demonstrating that Eq. `(6)` fails without boundary
support. -/
theorem poly_offBoundary_counterexample_m3_n4 :
    let γ₀ : Finset (EuclideanSpace ℝ (Fin 2)) := insert 0 (polyBeta 3); polyBeta 3 ⊆ γ₀ ∧
    γ₀.card = 4 ∧
    (∑ i : Fin 3, (γ₀.filter (· ∈ polySide 3 i)).card) = 6 ∧
    (∀ b ∈ polyBeta 3, 0 < polyMeasure 3 (voronoiRegion γ₀ b)) ∧
    distortion (polyMeasure 3) γ₀ = 1 / 6 ∧
    condQuantError (polyMeasure 3) (polyBeta 3) 4 ≤ 1 / 6 ∧
    (1 / 6 : ℝ) < 3 / 16 ∧
    (3 / 16 : ℝ) < Real.sin (Real.pi / 3) ^ 2 / 3 := by
  dsimp only; set γ₀ : Finset (EuclideanSpace ℝ (Fin 2)) := insert 0 (polyBeta 3)
  have h0_not_beta : (0 : EuclideanSpace ℝ (Fin 2)) ∉ polyBeta 3 := by
    intro h0; simp only [polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at h0
    obtain ⟨k, hk⟩ := h0; have hnorm := norm_polyVertex 3 k; rw [hk, norm_zero] at hnorm
    norm_num at hnorm
  have hβ_sub : polyBeta 3 ⊆ γ₀ := Finset.subset_insert _ _
  have hcard : γ₀.card = 4 := by
    rw [Finset.card_insert_of_notMem h0_not_beta, card_polyBeta (le_refl 3)]
  have hrot3_zero : ∀ r : ℕ, (polyRot 3 ^ r) 0 = 0 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih]; ext k; fin_cases k <;> simp
  have hside_filter : ∀ i : Fin 3, γ₀.filter (· ∈ polySide 3 i) =
      {polyVertex 3 i, polyVertex 3 ⟨(i.1 + 1) % 3, Nat.mod_lt _ i.pos⟩} := by
    intro i; ext p; simp only [γ₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨k, rfl⟩, hp_side⟩
      · exfalso; rcases hp_side with ⟨t, _, ht⟩
        have hnorm_sq : ‖polySideParam 3 i t‖ ^ 2 = 0 := by rw [ht]; norm_num
        rw [polySideParam_eq_polySideIsom (le_refl 3) i t,
          ← polyRot_pow_polySideIsom (le_refl 3) i _, ← dist_zero_right, ← hrot3_zero i.1,
          (polyRot 3 ^ i.1).dist_eq, dist_zero_right, polySideIsom_zero (le_refl 3),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm_sq
        simp only [Fin.isValue, PiLp.add_apply, embedReal_apply_zero, embedReal_apply_one,
          polyBaseOffset_apply_zero, polyBaseOffset_apply_one, add_zero, zero_add,
          Real.norm_eq_abs, sq_abs] at hnorm_sq
        norm_num at hnorm_sq; nlinarith [sq_nonneg ((2 * t - 1) * Real.sin (Real.pi / 3)),
          sq_nonneg (Real.cos (Real.pi / 3)), sq_nonneg (Real.sin (Real.pi / 3)),
          Real.sin_sq_add_cos_sq (Real.pi / 3)]
      · rcases (polyVertex_mem_polySide_iff (le_refl 3) i k).mp hp_side with hki | hki
        · exact Or.inl (congr_arg (polyVertex 3) hki)
        · exact Or.inr (congr_arg (polyVertex 3) hki)
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ⟨i, rfl⟩, polyVertex_mem_polySide_left 3 i⟩
      · exact ⟨Or.inr ⟨_, rfl⟩, polyVertex_mem_polySide_right 3 i⟩
  have hsum_sides : (∑ i : Fin 3, (γ₀.filter (· ∈ polySide 3 i)).card) = 6 := by
    simp_rw [hside_filter]; have hpair : ∀ i : Fin 3, ({polyVertex 3 i,
        polyVertex 3 ⟨(i.1 + 1) % 3, Nat.mod_lt _ i.pos⟩} :
        Finset (EuclideanSpace ℝ (Fin 2))).card = 2 := by
      intro i; refine Finset.card_pair fun heq ↦ ?_
      have hv := congr_arg Fin.val (polyVertex_injective (le_refl 3) heq)
      dsimp only at hv; have hi := i.isLt; omega
    simp [hpair]
  set s : ℝ := Real.sin (Real.pi / 3); have hs : 0 < s := sin_pi_div_pos (le_refl 3)
  have hs2 : s ^ 2 = 3 / 4 := sin_pi_div_three_sq
  have hdist_point : ∀ (i : Fin 3) (u : ℝ), -s ≤ u → u ≤ s → minSqDist γ₀ (polySideIsom 3 i u) =
        min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) := by
    intro i u hu1 hu2; have h0_sq : dist (polySideIsom 3 i u) 0 ^ 2 = u ^ 2 + 1 / 4 := by
      rw [← polyRot_pow_polySideIsom (le_refl 3) i u, ← hrot3_zero i.1, (polyRot 3 ^ i.1).dist_eq,
        polySideIsom_zero (le_refl 3), EuclideanSpace.dist_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)]
      simp [Real.cos_pi_div_three, sq_abs]; ring
    have hv2_sq : dist (polySideIsom 3 i u)
        (polyVertex 3 ⟨(i.1 + 2) % 3, Nat.mod_lt _ i.pos⟩) ^ 2 = u ^ 2 + 9 / 4 := by
      have hrot : (polyRot 3 ^ i.1).symm (polyVertex 3 ⟨(i.1 + 2) % 3, Nat.mod_lt _ i.pos⟩) =
          polyVertex 3 ⟨2, by omega⟩ := by
        simpa [Nat.mod_eq_of_lt (by omega : 2 < 3)] using polyRot_symm_polyVertex (le_refl 3) i 2
      rw [← polyRot_pow_polySideIsom (le_refl 3) i u, ← (polyRot 3 ^ i.1).symm.dist_eq, hrot,
        (polyRot 3 ^ i.1).symm_apply_apply, polySideIsom_zero (le_refl 3), EuclideanSpace.dist_eq,
        Fin.sum_univ_two, Real.sq_sqrt (by positivity), tri_vertex_two_apply_zero,
        tri_vertex_two_apply_one]
      simp [Real.cos_pi_div_three, Real.dist_eq, sq_abs]; norm_num
    have hγ₀_eq : γ₀ = {0, polyVertex 3 i, polyVertex 3 ⟨(i.1 + 1) % 3, Nat.mod_lt _ i.pos⟩,
        polyVertex 3 ⟨(i.1 + 2) % 3, Nat.mod_lt _ i.pos⟩} := by
      ext q; simp only [γ₀, Finset.mem_insert, Finset.mem_singleton, polyBeta_def,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · exact Or.inl rfl
        · fin_cases i <;> fin_cases k <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    rw [hγ₀_eq]; simp only [minSqDist_of_nonempty, Finset.insert_nonempty,
      Finset.singleton_nonempty, Finset.inf'_insert, Finset.inf'_singleton]
    change min (dist (polySideIsom 3 i u) 0 ^ 2)
      (min (dist (polySideIsom 3 i u) (polyVertex 3 i) ^ 2)
        (min (dist (polySideIsom 3 i u) (polyVertex 3 ⟨(i.1 + 1) % 3, Nat.mod_lt _ i.pos⟩) ^ 2)
          (dist (polySideIsom 3 i u) (polyVertex 3 ⟨(i.1 + 2) % 3, Nat.mod_lt _ i.pos⟩) ^ 2))) = _
    rw [h0_sq, sq_dist_polySideIsom_left (le_refl 3) i u,
      sq_dist_polySideIsom_right (le_refl 3) i u, hv2_sq]
    dsimp [s]; rw [min_eq_left (by nlinarith : (u - Real.sin (Real.pi / 3)) ^ 2 ≤ u ^ 2 + 9 / 4)]
  have hdist_total : distortion (polyMeasure 3) γ₀ = 1 / 6 := by
    rw [distortion_polyMeasure_eq_sum_sides (le_refl 3) γ₀]
    have hside_val : ∀ i : Fin 3, setDistortion (polyMeasure 3) γ₀ (polySide 3 i) = 1 / 18 := by
      intro i; rw [setDistortion_polySide_eq_integral (le_refl 3) γ₀ i]
      change (2 * (3 : ℝ) * s)⁻¹ * ∫ u in (-s)..s, minSqDist γ₀ (polySideIsom 3 i u) = 1 / 18
      rw [show ∫ u in (-s)..s, minSqDist γ₀ (polySideIsom 3 i u) =
          ∫ u in (-s)..s, min (u ^ 2 + 1 / 4) (min ((u + s) ^ 2) ((u - s) ^ 2)) by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu; exact hdist_point i u hu.1 hu.2,
        integral_min_three_quads hs hs2]; field_simp [hs.ne']; ring
    simp [hside_val]; norm_num
  have hvor_pos : ∀ b ∈ polyBeta 3, 0 < polyMeasure 3 (voronoiRegion γ₀ b) := by
    intro b hb; simp only [polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hb
    obtain ⟨i, rfl⟩ := hb; have hsub_vor : (polySideIsom 3 i '' Set.Ioo (-s) (-s / 3)) ⊆
        voronoiRegion γ₀ (polyVertex 3 i) := by
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [mem_voronoiRegion_iff_sq (hβ_sub (polyVertex_mem_polyBeta 3 i)) (polySideIsom 3 i u),
        sq_dist_polySideIsom_left (le_refl 3) i u, hdist_point i u hu1.le (by linarith),
        min_three_quads_left hs hs2 hu1.le hu2.le]; rfl
    exact lt_of_lt_of_le
      (polyMeasure_Ioo_side_pos (le_refl 3) i le_rfl (by linarith) (by linarith))
      (measure_mono hsub_vor)
  have herr_le : condQuantError (polyMeasure 3) (polyBeta 3) 4 ≤ 1 / 6 := by
    rw [← hdist_total]; exact condQuantError_le_distortion_of_subset (polyMeasure 3) (polyBeta 3)
      (by rw [card_polyBeta (le_refl 3)]; norm_num) hβ_sub hcard.le
  refine ⟨hβ_sub, hcard, hsum_sides, hvor_pos, hdist_total, herr_le, by norm_num, ?_⟩
  rw [sin_pi_div_three_sq]; norm_num

end OffBoundaryCounterexample

section Theorem56

private lemma polyMeasure_condQuantError_upper {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    condQuantError (polyMeasure m) (polyBeta m) n ≤
      Real.sin (Real.pi / m) ^ 2 / (3 * ((n / m : ℕ) : ℝ) ^ 2) := by
  let k : ℕ := n / m; have hk1 : 1 ≤ k := Nat.div_pos hmn (by omega)
  let counts : Fin m → ℕ := fun _ ↦ k + 1
  have hcard : (polyCodebook m counts).card = m * k := by
    rw [card_polyCodebook hm fun _ ↦ by dsimp [counts]; omega]
    simp only [counts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc m * (k + 1) - m = m * k + m - m := by ring_nf
      _ = m * k := Nat.add_sub_cancel _ _
  have hdist : distortion (polyMeasure m) (polyCodebook m counts) =
      Real.sin (Real.pi / m) ^ 2 / (3 * (k : ℝ) ^ 2) := by
    rw [distortion_polyCodebook_balanced hm hk1 fun _ ↦ ⟨le_rfl, by omega⟩, polyDistortion_def]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    field_simp [hm_pos.ne', hk_pos.ne']
  refine le_trans (condQuantError_antitone (polyMeasure m) (polyBeta m) (Nat.mul_div_le n m)) ?_
  rw [← hdist]
  exact condQuantError_le_distortion_of_subset (polyMeasure m) (polyBeta m)
    (by rw [card_polyBeta hm]; exact Nat.le_mul_of_pos_right m hk1)
    (polyBeta_subset_polyCodebook hm fun _ ↦ by dsimp [counts]; omega) hcard.le

private lemma exists_shrunk_side_separation {m : ℕ} (hm : 3 ≤ m) {η : ℝ}
    (hη0 : 0 < η) (hηs : η < Real.sin (Real.pi / m)) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i j : Fin m), i ≠ j →
      ∀ u ∈ Set.Icc (-Real.sin (Real.pi / m) + η) (Real.sin (Real.pi / m) - η),
      ∀ v ∈ Set.Icc (-Real.sin (Real.pi / m) + η) (Real.sin (Real.pi / m) - η),
        d ≤ dist (polySideIsom m i u) (polySideIsom m j v) := by
  set s : ℝ := Real.sin (Real.pi / m); let i0 : Fin m := ⟨0, by omega⟩
  have h_one : ∀ j : Fin m, j ≠ i0 → ∃ dj : ℝ, 0 < dj ∧
      ∀ u ∈ Set.Icc (-s + η) (s - η), ∀ q ∈ polySide m j, dj ≤ dist (polySideIsom m i0 u) q := by
    intro j hj0
    have hne_prod : ((polySideIsom m i0 '' Set.Icc (-s + η) (s - η)) ×ˢ polySide m j).Nonempty :=
      Set.Nonempty.prod ⟨polySideIsom m i0 0, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩
        ⟨polyVertex m j, polyVertex_mem_polySide_left m j⟩
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmin⟩ :=
      ((isCompact_Icc.image (isometry_polySideIsom m i0).continuous).prod
        (isCompact_polySide m j)).exists_isMinOn hne_prod
        (continuous_fst.dist continuous_snd).continuousOn
    refine ⟨dist p₀ q₀, dist_pos.mpr fun heq ↦ ?_, fun u hu q hq ↦
      @hmin (polySideIsom m i0 u, q) ⟨⟨u, hu, rfl⟩, hq⟩⟩
    rcases hp₀ with ⟨u₀, ⟨hu1, hu2⟩, rfl⟩
    have hmem0 : polySideIsom m i0 u₀ ∈ polySide m i0 := by
      rw [polySide_eq_image_polySideIsom hm i0]; exact ⟨u₀, ⟨by linarith, by linarith⟩, rfl⟩
    have hbeta := polySide_inter_subset_polyBeta hm hj0.symm ⟨hmem0, heq ▸ hq₀⟩
    simp only [Finset.mem_coe, polyBeta_def, Finset.mem_image, Finset.mem_univ,
      true_and] at hbeta
    obtain ⟨k, hk⟩ := hbeta
    rcases (polyVertex_mem_polySide_iff hm i0 k).mp (hk ▸ hmem0) with rfl | hk1
    · have h0 : polySideParam m i0 0 = polyVertex m i0 := by simp [polySideParam_def]
      rw [← h0, polySideParam_eq_polySideIsom hm i0 0] at hk
      have := (isometry_polySideIsom m i0).injective hk; linarith
    · rw [hk1] at hk
      have h1 : polySideParam m i0 1 = polyVertex m ⟨(i0.1 + 1) % m, Nat.mod_lt _ i0.pos⟩ := by
        simp [polySideParam_def]
      rw [← h1, polySideParam_eq_polySideIsom hm i0 1] at hk
      have := (isometry_polySideIsom m i0).injective hk; linarith
  classical
  let others : Finset (Fin m) := Finset.univ.erase i0
  have hothers_ne : others.Nonempty := ⟨⟨1, by omega⟩,
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i0]; omega), Finset.mem_univ _⟩⟩
  let dj_fn : Fin m → ℝ := fun j ↦ if hj : j ≠ i0 then Classical.choose (h_one j hj) else 1
  refine ⟨others.inf' hothers_ne dj_fn, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; intro j hj; have hj_ne := (Finset.mem_erase.mp hj).1
    dsimp [dj_fn]; rw [dite_eq_left (fun h ↦ hj_ne h)]
    exact (Classical.choose_spec (h_one j hj_ne)).1
  · intro i j hij u hu v hv
    let j_rot : Fin m := ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩
    have hj_rot_ne : j_rot ≠ i0 := mod_sub_ne_zero (by omega) hij.symm
    have hrot_i : (polyRot m ^ i.1).symm (polySideIsom m i u) = polySideIsom m i0 u := by
      simpa [Nat.add_sub_cancel_left, Nat.mod_self] using polyRot_symm_polySideIsom hm i i u
    have hrot_j : (polyRot m ^ i.1).symm (polySideIsom m j v) ∈ polySide m j_rot := by
      rw [polySide_eq_image_polySideIsom hm j_rot]
      exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
        (polyRot_symm_polySideIsom hm i j v).symm⟩
    have hinf_le : others.inf' hothers_ne dj_fn ≤ dj_fn j_rot :=
      Finset.inf'_le dj_fn (Finset.mem_erase.mpr ⟨hj_rot_ne, Finset.mem_univ _⟩)
    dsimp [dj_fn] at hinf_le; rw [dite_eq_left (fun h ↦ hj_rot_ne h)] at hinf_le
    refine le_trans hinf_le ?_; rw [← (polyRot m ^ i.1).symm.dist_eq, hrot_i]
    exact (Classical.choose_spec (h_one j_rot hj_rot_ne)).2 u hu _ hrot_j

private lemma sum_inv_sq_ge_jensen {m : ℕ} (hm : 3 ≤ m) (y : Fin m → ℝ)
    (hy : ∀ i : Fin m, 0 < y i) :
    (m : ℝ) ^ 3 / (∑ i : Fin m, y i) ^ 2 ≤ ∑ i : Fin m, 1 / y i ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsum_pos : 0 < ∑ i : Fin m, y i :=
    Finset.sum_pos (fun i _ ↦ hy i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set y₀ : ℝ := (∑ i : Fin m, y i) / (m : ℝ); have hy₀ : 0 < y₀ := div_pos hsum_pos hm_pos
  have hsum_tan : ∑ i : Fin m, (1 / y₀ ^ 2 - (2 / y₀ ^ 3) * (y i - y₀)) ≤
      ∑ i : Fin m, 1 / y i ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_; have hyi := hy i; rw [sub_le_iff_le_add]
    have hident : 1 / y i ^ 2 + (2 / y₀ ^ 3) * (y i - y₀) - 1 / y₀ ^ 2 =
        (y i - y₀) ^ 2 * (2 * y i + y₀) / (y i ^ 2 * y₀ ^ 3) := by
      field_simp [hyi.ne', hy₀.ne']; ring
    have hnn : 0 ≤ 1 / y i ^ 2 + (2 / y₀ ^ 3) * (y i - y₀) - 1 / y₀ ^ 2 := by
      rw [hident]; positivity
    linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_tan
  have hzero : ∑ i : Fin m, y i - (m : ℝ) * y₀ = 0 := by dsimp [y₀]; field_simp [hm_pos.ne']; ring
  have hlhs : (m : ℝ) * (1 / y₀ ^ 2) = (m : ℝ) ^ 3 / (∑ i : Fin m, y i) ^ 2 := by
    dsimp [y₀]; field_simp [hm_pos.ne', hsum_pos.ne']
  rw [hzero, mul_zero, sub_zero, hlhs] at hsum_tan; exact hsum_tan

private lemma integral_min_gap_ge {a b d u₀ : ℝ} (hab : a < b) (hd : 0 < d)
    (hu₀ : u₀ ∈ Set.Icc a b) {S_i : Finset ℝ} (hS_ne : S_i.Nonempty)
    (hgap_u₀ : (d / 2) ^ 2 ≤ minSqDist S_i u₀) :
    min (d / 4) ((b - a) / 2) * (d / 4) ^ 2 ≤
      ∫ u in a..b, min ((d / 2) ^ 2) (minSqDist S_i u) := by
  let δ₀ : ℝ := min (d / 4) ((b - a) / 2)
  have hu₀1 : a ≤ u₀ := hu₀.1; have hu₀2 : u₀ ≤ b := hu₀.2
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith)
  have hδ₀_ba : 2 * δ₀ ≤ b - a := by
    have := min_le_right (d / 4) ((b - a) / 2); dsimp [δ₀]; linarith
  have hδ₀_d4 : δ₀ ≤ d / 4 := min_le_left _ _
  have h_near : ∀ u : ℝ, |u - u₀| ≤ d / 4 →
      (d / 4) ^ 2 ≤ min ((d / 2) ^ 2) (minSqDist S_i u) := by
    intro u hu_near; refine le_min (by nlinarith) ?_
    rw [minSqDist_of_nonempty hS_ne, Finset.le_inf'_iff]; intro c hc; rw [Real.dist_eq]
    have hc_u₀ : (d / 2) ^ 2 ≤ |u₀ - c| ^ 2 := by
      rw [sq_abs]; exact le_trans hgap_u₀ (by simpa [Real.dist_eq] using minSqDist_le hc u₀)
    have habs_u₀ : d / 2 ≤ |u₀ - c| := by nlinarith [abs_nonneg (u₀ - c)]
    have habs_u : d / 4 ≤ |u - c| := by
      have htri : |u₀ - c| ≤ |u - u₀| + |u - c| := by
        simpa [sub_add_sub_cancel, abs_sub_comm u₀ u] using abs_add_le (u₀ - u) (u - c)
      linarith
    nlinarith [sq_abs (u - c), abs_nonneg (u - c)]
  have hint_min : IntervalIntegrable (fun u ↦ min ((d / 2) ^ 2) (minSqDist S_i u)) volume a b :=
    (Continuous.min continuous_const (continuous_minSqDist S_i)).intervalIntegrable a b
  have h_box : ∀ x y : ℝ, a ≤ x → x ≤ u₀ → u₀ ≤ y → y ≤ b → y - x = δ₀ →
      δ₀ * (d / 4) ^ 2 ≤ ∫ u in a..b, min ((d / 2) ^ 2) (minSqDist S_i u) := by
    intro x y hax hxu₀ hu₀y hyb hyx; have hxy : x ≤ y := le_trans hxu₀ hu₀y
    refine le_trans ?_ (integral_sub_le_of_nonneg hint_min hax hxy hyb fun _ _ ↦
      le_min (sq_nonneg _) (minSqDist_nonneg S_i _))
    rw [← show ∫ _ in x..y, (d / 4) ^ 2 = δ₀ * (d / 4) ^ 2 by
      rw [intervalIntegral.integral_const, smul_eq_mul, hyx]]
    refine intervalIntegral.integral_mono_on hxy
      ((continuous_const : Continuous fun _ : ℝ ↦ (d / 4) ^ 2).intervalIntegrable _ _)
      (hint_min.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hax, le_trans hxy hyb⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨le_trans hax hxy, hyb⟩)))) fun u hu ↦ h_near u ?_
    rw [abs_le]; exact ⟨by linarith [hu.1, hu₀y], by linarith [hu.2, hxu₀]⟩
  by_cases hu_left : u₀ + δ₀ ≤ b
  · exact h_box u₀ (u₀ + δ₀) hu₀.1 le_rfl (by linarith) hu_left (by ring)
  · push Not at hu_left
    exact h_box (u₀ - δ₀) u₀ (by linarith) (by linarith) le_rfl hu₀.2 (by ring)

private lemma polyMeasure_condQuantError_lower_eta {m : ℕ} (hm : 3 ≤ m) {η : ℝ}
    (hη0 : 0 < η) (hηs : η < Real.sin (Real.pi / m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, m ≤ n → min c₀ ((m : ℝ) ^ 2 * (Real.sin (Real.pi / m) - η) ^ 3 /
        (3 * Real.sin (Real.pi / m) * ((n : ℝ) + (m : ℝ)) ^ 2)) ≤
        condQuantError (polyMeasure m) (polyBeta m) n := by
  classical
  set s : ℝ := Real.sin (Real.pi / m); have hs : 0 < s := sin_pi_div_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨d, hd, hsep⟩ := exists_shrunk_side_separation hm hη0 hηs
  let δ₀ : ℝ := min (d / 4) (((s - η) - (-s + η)) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by linarith)
  let c₀ : ℝ := (2 * (m : ℝ) * s)⁻¹ * (δ₀ * (d / 4) ^ 2)
  refine ⟨c₀, by positivity, fun n hmn ↦ ?_⟩
  rw [condQuantError_eq_sInf_superset (polyMeasure m) (polyBeta m)
    (by rw [card_polyBeta hm]; exact hmn)]
  refine le_csInf ⟨distortion (polyMeasure m) (polyBeta m), polyBeta m, le_rfl,
    by rw [card_polyBeta hm]; exact hmn, rfl⟩ ?_
  rintro _ ⟨γ, hβ, hcard, rfl⟩
  let G : Fin m → Finset (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    γ.filter (fun p ↦ ∃ u ∈ Set.Icc (-s + η) (s - η), dist p (polySideIsom m i u) < d / 2)
  have hG_disj : Pairwise fun i j ↦ Disjoint (G i) (G j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro p hpi hpj
    obtain ⟨_, u, hu, hdu⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, v, hv, hdv⟩ := Finset.mem_filter.mp hpj
    have htri := dist_triangle_left (polySideIsom m i u) (polySideIsom m j v) p
    have hse := hsep i j hij u hu v hv; linarith
  have hG_sum : ∑ i : Fin m, (G i).card ≤ n := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hG_disj hij)]
    refine le_trans (Finset.card_le_card fun p hp ↦ ?_) hcard
    rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, hpi⟩ := hp; exact (Finset.mem_filter.mp hpi).1
  have hside_bound : ∀ i : Fin m,
      min c₀ ((s - η) ^ 3 / (3 * (m : ℝ) * s * (((G i).card : ℝ) + 1) ^ 2)) ≤
        setDistortion (polyMeasure m) γ (polySide m i) := by
    intro i; rw [setDistortion_polySide_eq_integral hm γ i]
    let clamp : ℝ → ℝ := fun x ↦ max (-s + η) (min (s - η) x)
    let S_i : Finset ℝ :=
      insert (-s + η) (insert (s - η) ((G i).image (clamp ∘ polySideCoord m i)))
    have hS_left : -s + η ∈ S_i := Finset.mem_insert_self _ _
    have hS_right : s - η ∈ S_i := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hS_sub : (S_i : Set ℝ) ⊆ Set.Icc (-s + η) (s - η) := by
      intro c hc; simp only [S_i, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at hc
      rcases hc with rfl | rfl | ⟨p, _, rfl⟩
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hS_card_le : S_i.card ≤ (G i).card + 2 := by
      dsimp [S_i]
      have h1 := Finset.card_insert_le (-s + η)
        (insert (s - η) ((G i).image (clamp ∘ polySideCoord m i)))
      have h2 := Finset.card_insert_le (s - η) ((G i).image (clamp ∘ polySideCoord m i))
      have h3 := Finset.card_image_le (s := G i) (f := clamp ∘ polySideCoord m i); omega
    have hS_card_ge2 : 2 ≤ S_i.card := by
      simpa [Finset.card_pair (by linarith : -s + η ≠ s - η)] using
        Finset.card_le_card (show ({-s + η, s - η} : Finset ℝ) ⊆ S_i by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hS_left
          · rw [Finset.mem_singleton.mp hx]; exact hS_right)
    have hpt_bound : ∀ u ∈ Set.Icc (-s + η) (s - η),
        min ((d / 2) ^ 2) (minSqDist S_i u) ≤ minSqDist γ (polySideIsom m i u) := by
      intro u hu; have hγ_ne : γ.Nonempty := ⟨polyVertex m i, hβ (polyVertex_mem_polyBeta m i)⟩
      rw [minSqDist_of_nonempty hγ_ne, Finset.le_inf'_iff hγ_ne]; intro p hp
      by_cases hpG : p ∈ G i
      · refine min_le_of_right_le (le_trans (minSqDist_le (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpG))) u) ?_)
        rw [Real.dist_eq, sq_abs, sq_dist_polySideIsom_eq]
        set x₀ : ℝ := polySideCoord m i p
        have hclamp_dist : (u - clamp x₀) ^ 2 ≤ (u - x₀) ^ 2 := by
          dsimp [clamp]; by_cases hhi : s - η ≤ x₀
          · rw [min_eq_left hhi, max_eq_right (by linarith)]; nlinarith [hu.2]
          · push Not at hhi; rw [min_eq_right hhi.le]; by_cases hlo : x₀ ≤ -s + η
            · rw [max_eq_left hlo]; nlinarith [hu.1]
            · push Not at hlo; rw [max_eq_right hlo.le]
        dsimp only [Function.comp_apply]
        nlinarith [sq_nonneg (((polyRot m ^ i.1).symm p - polyBaseOffset m) 1)]
      · refine min_le_of_left_le ?_; have hge_d2 : d / 2 ≤ dist (polySideIsom m i u) p := by
          by_contra hlt_d2; push Not at hlt_d2
          exact hpG (Finset.mem_filter.mpr ⟨hp, u, hu, by rwa [dist_comm]⟩)
        nlinarith [dist_nonneg (x := polySideIsom m i u) (y := p)]
    have hint_full : IntervalIntegrable (fun u ↦ minSqDist γ (polySideIsom m i u)) volume (-s) s :=
      ((continuous_minSqDist γ).comp (isometry_polySideIsom m i).continuous).intervalIntegrable _ _
    have hint_sub : ∫ u in (-s + η)..(s - η), minSqDist γ (polySideIsom m i u) ≤
        ∫ u in (-s)..s, minSqDist γ (polySideIsom m i u) :=
      integral_sub_le_of_nonneg hint_full (by linarith) (by linarith) (by linarith)
        fun _ _ ↦ minSqDist_nonneg γ _
    have hint_cap : IntervalIntegrable
        (fun u ↦ min ((d / 2) ^ 2) (minSqDist S_i u)) volume (-s + η) (s - η) :=
      (Continuous.min continuous_const (continuous_minSqDist S_i)).intervalIntegrable _ _
    have hint_mono : ∫ u in (-s + η)..(s - η), min ((d / 2) ^ 2) (minSqDist S_i u) ≤
        ∫ u in (-s)..s, minSqDist γ (polySideIsom m i u) :=
      le_trans (intervalIntegral.integral_mono_on (by linarith) hint_cap
        (hint_full.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))) hpt_bound) hint_sub
    by_cases hgap : ∃ u₀ ∈ Set.Icc (-s + η) (s - η), (d / 2) ^ 2 ≤ minSqDist S_i u₀
    · obtain ⟨u₀, hu₀, hgap_u₀⟩ := hgap
      refine min_le_of_left_le (mul_le_mul_of_nonneg_left
        (le_trans (integral_min_gap_ge (by linarith) hd hu₀ ⟨-s + η, hS_left⟩ hgap_u₀) hint_mono)
        (by positivity))
    · push Not at hgap
      have heq_min : ∫ u in (-s + η)..(s - η), min ((d / 2) ^ 2) (minSqDist S_i u) =
          ∫ u in (-s + η)..(s - η), minSqDist S_i u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact min_eq_right (hgap u hu).le
      refine min_le_of_right_le ?_
      have hS1_pos : (0 : ℝ) < (S_i.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (S_i.card : ℝ) := by exact_mod_cast hS_card_ge2
        linarith
      have hS1_le : (S_i.card : ℝ) - 1 ≤ ((G i).card : ℝ) + 1 := by
        have : (S_i.card : ℝ) ≤ ((G i).card : ℝ) + 2 := by exact_mod_cast hS_card_le
        linarith
      have hval_le : (s - η) ^ 3 / (3 * (m : ℝ) * s * (((G i).card : ℝ) + 1) ^ 2) ≤
          (2 * (m : ℝ) * s)⁻¹ *
            (((s - η) - (-s + η)) ^ 3 / (12 * ((S_i.card : ℝ) - 1) ^ 2)) := by
        rw [show ((s - η) - (-s + η)) ^ 3 = 8 * (s - η) ^ 3 by ring,
          show (2 * (m : ℝ) * s)⁻¹ * (8 * (s - η) ^ 3 / (12 * ((S_i.card : ℝ) - 1) ^ 2)) =
            (s - η) ^ 3 / (3 * (m : ℝ) * s * ((S_i.card : ℝ) - 1) ^ 2) by
          field_simp [hm_pos.ne', hs.ne', hS1_pos.ne']; ring]
        exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) 3) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS1_pos.le hS1_le 2) (by positivity))
      refine le_trans hval_le (mul_le_mul_of_nonneg_left
        (le_trans (integral_minSqDist_ge_both hS_left hS_right hS_sub hS_card_ge2 rfl) ?_)
        (by positivity))
      rw [← heq_min]; exact hint_mono
  rw [distortion_polyMeasure_eq_sum_sides hm γ]
  by_cases hbig : ∃ i : Fin m, c₀ ≤ setDistortion (polyMeasure m) γ (polySide m i)
  · obtain ⟨i₀, hi₀⟩ := hbig; exact min_le_of_left_le (le_trans hi₀
      (Finset.single_le_sum (fun i _ ↦ setDistortion_nonneg (polyMeasure m) γ (polySide m i))
        (Finset.mem_univ i₀)))
  · push Not at hbig; refine min_le_of_right_le ?_
    have hsum_ge : ∑ i : Fin m, (s - η) ^ 3 / (3 * (m : ℝ) * s * (((G i).card : ℝ) + 1) ^ 2) ≤
        ∑ i : Fin m, setDistortion (polyMeasure m) γ (polySide m i) :=
      Finset.sum_le_sum fun i _ ↦ (min_le_iff.mp (hside_bound i)).resolve_left
        (not_le.mpr (hbig i))
    have hfactor : ∑ i : Fin m, (s - η) ^ 3 / (3 * (m : ℝ) * s * (((G i).card : ℝ) + 1) ^ 2) =
        ((s - η) ^ 3 / (3 * (m : ℝ) * s)) * ∑ i : Fin m, 1 / (((G i).card : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp
    rw [hfactor] at hsum_ge
    have hsum_y : ∑ i : Fin m, (((G i).card : ℝ) + 1) ≤ (n : ℝ) + (m : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hG_cast : (∑ i : Fin m, ((G i).card : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hG_sum
      linarith
    have hsum_y_pos : 0 < ∑ i : Fin m, (((G i).card : ℝ) + 1) :=
      Finset.sum_pos (fun _ _ ↦ by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hjen2 : (m : ℝ) ^ 3 / ((n : ℝ) + (m : ℝ)) ^ 2 ≤
        ∑ i : Fin m, 1 / (((G i).card : ℝ) + 1) ^ 2 :=
      le_trans (div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg m) 3)
        (pow_pos hsum_y_pos 2) (pow_le_pow_left₀ hsum_y_pos.le hsum_y 2))
        (sum_inv_sq_ge_jensen hm (fun i : Fin m ↦ ((G i).card : ℝ) + 1) (fun _ ↦ by positivity))
    have hrew : (m : ℝ) ^ 2 * (s - η) ^ 3 / (3 * s * ((n : ℝ) + (m : ℝ)) ^ 2) =
        ((s - η) ^ 3 / (3 * (m : ℝ) * s)) * ((m : ℝ) ^ 3 / ((n : ℝ) + (m : ℝ)) ^ 2) := by
      field_simp [hm_pos.ne', hs.ne', show (n : ℝ) + (m : ℝ) ≠ 0 by positivity]
    rw [hrew]; exact le_trans (mul_le_mul_of_nonneg_left hjen2 (by positivity)) hsum_ge

private lemma tendsto_polyMeasure_condQuantError {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (fun n : ℕ ↦ condQuantError (polyMeasure m) (polyBeta m) n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set s : ℝ := Real.sin (Real.pi / m)
  obtain ⟨K, hK⟩ := exists_nat_gt (s / Real.sqrt (3 * ε)); refine ⟨m * (max K 1), fun n hn ↦ ?_⟩
  have hmn : m ≤ n := le_trans (Nat.le_mul_of_pos_right m (by positivity)) hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (condQuantError_nonneg (polyMeasure m) (polyBeta m) n)), sub_zero]
  have hk_ge : max K 1 ≤ n / m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hn)
  have hk_pos : (0 : ℝ) < ((n / m : ℕ) : ℝ) := by
    have : 1 ≤ n / m := le_trans (le_max_right K 1) hk_ge; exact_mod_cast (by omega : 0 < n / m)
  have hK_lt : s / Real.sqrt (3 * ε) < ((n / m : ℕ) : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hk_ge)
  have hsq : s ^ 2 < 3 * ε * ((n / m : ℕ) : ℝ) ^ 2 := by
    have h1 := pow_lt_pow_left₀ ((div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hK_lt)
      (sin_pi_div_pos hm).le two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; linarith
  refine lt_of_le_of_lt (polyMeasure_condQuantError_upper hm hmn) ?_
  rw [div_lt_iff₀ (by positivity)]; linarith

/-- Theorem 5.6 limit: $V_\infty = \lim_{n \to \infty} V_n = 0$ unconditionally
for `polyMeasure m` ($m \ge 3$). -/
theorem theo45_condQuantLim {m : ℕ} (hm : 3 ≤ m) :
    condQuantLim (polyMeasure m) (polyBeta m) = 0 :=
  condQuantLim_eq_of_tendsto (tendsto_polyMeasure_condQuantError hm)

/-- Theorem 5.6: the $1$-dimensional conditional quantization coefficient of
`polyMeasure m` with respect to `polyBeta m` exists unconditionally over all finite codebooks in
$\mathbb{R}^2$ and equals $\frac{1}{3} m^2 \sin^2(\pi / m)$. -/
theorem theo45_hasCondQuantCoeff {m : ℕ} (hm : 3 ≤ m) :
    HasCondQuantCoeff (polyMeasure m) (polyBeta m) 1
      ((1 / 3 : ℝ) * (m : ℝ) ^ 2 * Real.sin (Real.pi / m) ^ 2) := by
  rw [hasCondQuantCoeff_def]; have hseq : condQuantCoeffSeq (polyMeasure m) (polyBeta m) 1 =
      fun n : ℕ ↦ (n : ℝ) ^ 2 * condQuantError (polyMeasure m) (polyBeta m) n := by
    ext n; rw [condQuantCoeffSeq_def, theo45_condQuantLim hm]
    simp only [div_one, Real.rpow_two, sub_zero]
  rw [hseq]; set s : ℝ := Real.sin (Real.pi / m); have hs : 0 < s := sin_pi_div_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set L : ℝ := (1 / 3 : ℝ) * (m : ℝ) ^ 2 * s ^ 2; rw [Metric.tendsto_atTop]; intro ε hε
  have h_upper : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      (n : ℝ) ^ 2 * condQuantError (polyMeasure m) (polyBeta m) n < L + ε := by
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (3 * L / ε + 2); refine ⟨m * (max K₁ 2), fun n hn ↦ ?_⟩
    have hmn : m ≤ n := le_trans (Nat.le_mul_of_pos_right m (by positivity)) hn
    set k : ℕ := n / m; have hk_ge : max K₁ 2 ≤ k :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hn)
    have hk2 : 2 ≤ k := le_trans (le_max_right K₁ 2) hk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hn_le : (n : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := by
      have hcast : (n : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ n (by omega)).le
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
    have hmul : (n : ℝ) ^ 2 * condQuantError (polyMeasure m) (polyBeta m) n ≤
        L * (((k : ℝ) + 1) / (k : ℝ)) ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (polyMeasure_condQuantError_upper hm hmn) (sq_nonneg _)) ?_
      rw [← show ((m : ℝ) * ((k : ℝ) + 1)) ^ 2 * (s ^ 2 / (3 * (k : ℝ) ^ 2)) =
          L * (((k : ℝ) + 1) / (k : ℝ)) ^ 2 by dsimp [L]; field_simp [hk_pos.ne']]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2) (by positivity)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hinv_le : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
    have hratio : (((k : ℝ) + 1) / (k : ℝ)) ^ 2 ≤ 1 + 3 / (k : ℝ) := by
      rw [show ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) by field_simp [hk_pos.ne']]
      nlinarith [div_nonneg zero_le_one hk_pos.le,
        show (1 + 1 / (k : ℝ)) ^ 2 = 1 + 2 * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2 by ring,
        show 3 / (k : ℝ) = 3 * (1 / (k : ℝ)) by ring]
    have hK_lt : 3 * L / ε + 2 < (k : ℝ) :=
      lt_of_lt_of_le hK₁ (by exact_mod_cast le_trans (le_max_left K₁ 2) hk_ge)
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have h3k : 3 * L / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h3L := (div_lt_iff₀ hε).mp (by linarith : 3 * L / ε < (k : ℝ))
      nlinarith
    refine lt_of_le_of_lt hmul ?_
    nlinarith [show L * (1 + 3 / (k : ℝ)) = L + 3 * L / (k : ℝ) by ring]
  have h_lower : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      L - ε < (n : ℝ) ^ 2 * condQuantError (polyMeasure m) (polyBeta m) n := by
    let η : ℝ := min (s / 2) (ε / (2 * (m : ℝ) ^ 2 * s))
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hηs : η < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨c₀, hc₀, hlb⟩ := polyMeasure_condQuantError_lower_eta hm hη0 hηs
    let L_η : ℝ := (1 / 3 : ℝ) * (m : ℝ) ^ 2 * (s - η) ^ 3 / s
    have hL_close : L - ε / 2 ≤ L_η := by
      have hcub : 3 * s ^ 2 * η - 3 * s * η ^ 2 + η ^ 3 ≤ 3 * s ^ 2 * η := by
        nlinarith [mul_nonneg (sq_nonneg η) (show 0 ≤ 3 * s - η by linarith)]
      have h1 : (1 / 3 : ℝ) * (m : ℝ) ^ 2 * (3 * s ^ 2 * η - 3 * s * η ^ 2 + η ^ 3) / s ≤
          (m : ℝ) ^ 2 * s * η := by
        rw [div_le_iff₀ hs]; nlinarith [sq_nonneg (m : ℝ)]
      have h2 : (m : ℝ) ^ 2 * s * η ≤ ε / 2 := by
        have hmin := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) ^ 2 * s)).mp
          (min_le_right (s / 2) (ε / (2 * (m : ℝ) ^ 2 * s)))
        linarith
      have hdiff : L - L_η =
          (1 / 3 : ℝ) * (m : ℝ) ^ 2 * (3 * s ^ 2 * η - 3 * s * η ^ 2 + η ^ 3) / s := by
        dsimp [L, L_η]; field_simp [hs.ne']; ring
      linarith
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (Real.sqrt (L / c₀) + 4 * (m : ℝ) * L_η / ε + (m : ℝ))
    refine ⟨max m K₂, fun n hn ↦ ?_⟩
    have hmn : m ≤ n := le_trans (le_max_left m K₂) hn
    have hK₂_lt : Real.sqrt (L / c₀) + 4 * (m : ℝ) * L_η / ε + (m : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le hK₂ (by exact_mod_cast le_trans (le_max_right m K₂) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_η_pos : 0 < L_η := by dsimp [L_η]; positivity
    have h_c₀_big : L < (n : ℝ) ^ 2 * c₀ := by
      have h1 : Real.sqrt (L / c₀) < (n : ℝ) := by
        linarith [show 0 < 4 * (m : ℝ) * L_η / ε + (m : ℝ) by positivity]
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at h2; exact (div_lt_iff₀ hc₀).mp h2
    have h_quad_close : L_η - ε / 2 < L_η * ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 := by
      have h1 : 1 - ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 =
          (m : ℝ) * (2 * (n : ℝ) + (m : ℝ)) / ((n : ℝ) + (m : ℝ)) ^ 2 := by
        field_simp [show (n : ℝ) + (m : ℝ) ≠ 0 by positivity]; ring
      have h2 : (m : ℝ) * (2 * (n : ℝ) + (m : ℝ)) / ((n : ℝ) + (m : ℝ)) ^ 2 ≤
          2 * (m : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [sq_nonneg (m : ℝ)]
      have h3 : 4 * (m : ℝ) * L_η / ε < (n : ℝ) := by linarith [Real.sqrt_nonneg (L / c₀)]
      have hmul1 := (div_lt_iff₀ hε).mp h3
      have h4 : L_η * (2 * (m : ℝ) / (n : ℝ)) < ε / 2 := by
        rw [show L_η * (2 * (m : ℝ) / (n : ℝ)) = (2 * (m : ℝ) * L_η) / (n : ℝ) by ring,
          div_lt_iff₀ hn_pos]; linarith
      nlinarith
    have hrew_r :
        (n : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (s - η) ^ 3 / (3 * s * ((n : ℝ) + (m : ℝ)) ^ 2)) =
        L_η * ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 := by
      dsimp [L_η]; field_simp [hs.ne', show (n : ℝ) + (m : ℝ) ≠ 0 by positivity]
    rcases min_le_iff.mp (hlb n hmn) with h1 | h2
    · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ)); linarith
    · have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ)); rw [hrew_r] at this; linarith
  obtain ⟨N₁, hN₁⟩ := h_upper; obtain ⟨N₂, hN₂⟩ := h_lower; refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Theorem 5.6: the $1$-dimensional conditional quantization coefficient
`condQuantCoeff (polyMeasure m) (polyBeta m) 1` equals $\frac{1}{3} m^2 \sin^2(\pi / m)$
($m \ge 3$). -/
theorem theo45_condQuantCoeff {m : ℕ} (hm : 3 ≤ m) :
    condQuantCoeff (polyMeasure m) (polyBeta m) 1 =
      (1 / 3 : ℝ) * (m : ℝ) ^ 2 * Real.sin (Real.pi / m) ^ 2 :=
  (theo45_hasCondQuantCoeff hm).condQuantCoeff_eq

end Theorem56

end Papers.arxiv_2402_08036
