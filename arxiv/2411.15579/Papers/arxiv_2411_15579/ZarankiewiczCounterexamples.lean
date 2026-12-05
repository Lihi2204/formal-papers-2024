module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15579.ZarankiewiczSubcritical

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexamples for Boundary and Typographical Cases in Zarankiewicz Thresholds

This module formalizes four explicit counterexamples accompanying Section 7 and Appendix A
(`THM:Zaran-threshold`, `PROP:Zaran-p-large`, `CLAIM:Zaran-k-ast`, and eq. `(8)`) of
`arXiv:2411.15579` (*Phase transition of degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi
Liu, Jie Ma, and Oleg Pikhurko), proved under standard Lean axioms inside
`namespace Papers.arxiv_2411_15579`.

## Main declarations

- `counterexample_zaran_k_ast_eq8_factor_two`: explicit dyadic sequence at $\alpha = \beta = 5/8$,
  $p = 17/16$, $n = 2^{2048}$, $m = 2^{1417}$ showing eq. `(8)` (`arXiv-version.tex`, line 1903)
  with exponent $(p_* - 1)/\delta$ (rather than $2(p_* - 1)/\delta$) does not suffice for
  `CLAIM:Zaran-k-ast`.
- `counterexample_zaran_threshold_p_le_one`: $F = K_{1, 2}$ witness showing the super-threshold
  `THM:Zaran-threshold` bound fails at $p = 1$ even when $p_* = 2/3 < 1$.
- `counterexample_zaran_threshold_critical_p_lt_one`: $F = K_{2, 1}$ witness showing the critical
  `THM:Zaran-threshold` bound fails at $p = p_* = 2/3 < 1$.
- `counterexample_zaran_threshold_small_m_isolated`: witness with an isolated left vertex showing
  the `(\mathrm{leftActiveCount}(F) - 1) n^p + o_n(n^p) + o_m(m^p)` super-threshold bound requires
  $|W_1| \le m$.

## Formalization notes

1. Eq. `(8)` in Appendix A (`arXiv-version.tex`, line 1903) omits a factor of $2$ in the exponent
   $(p_* - 1)/\delta$ (`counterexample_zaran_k_ast_eq8_factor_two`).
2. `THM:Zaran-threshold` (`lines 1777–1790`) requires $p \ge 1$ in the critical case and $p > 1$
   in the super-threshold case (`counterexample_zaran_threshold_p_le_one`,
   `counterexample_zaran_threshold_critical_p_lt_one`), plus $|W_1| \le m$ (resp. $|W_2| \le n$)
   when $F$ may have isolated vertices (`counterexample_zaran_threshold_small_m_isolated`).
   See `Papers/arxiv_2411_15579/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter
open scoped SimpleGraph

section ZarankiewiczCounterexamples

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private def starBlockBipartite (m : ℕ) : SimpleGraph (Fin m ⊕ Fin (m ^ 2)) where
  Adj x y :=
    match x, y with
    | .inl u, .inr v => v.val / m = u.val
    | .inr v, .inl u => v.val / m = u.val
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private instance instDecidableRelStarBlockBipartite (m : ℕ) :
    DecidableRel (starBlockBipartite m).Adj := fun x y ↦ by
  dsimp only [starBlockBipartite]
  cases x <;> cases y <;> exact inferInstance

private lemma isBipartiteWith_starBlockBipartite (m : ℕ) :
    (starBlockBipartite m).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun {x y} hadj ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
  · cases x <;> cases y <;> simp only [starBlockBipartite] at hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private def regBipartite (A B d₀ : ℕ) : SimpleGraph (Fin A ⊕ Fin B) where
  Adj x y :=
    match x, y with
    | .inl u, .inr v => (v.val + B - u.val % B) % B < d₀
    | .inr v, .inl u => (v.val + B - u.val % B) % B < d₀
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private instance instDecidableRelRegBipartite (A B d₀ : ℕ) :
    DecidableRel (regBipartite A B d₀).Adj := fun x y ↦ by
  dsimp only [regBipartite]
  cases x <;> cases y <;> exact inferInstance

private lemma isBipartiteWith_regBipartite (A B d₀ : ℕ) :
    (regBipartite A B d₀).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun {x y} hadj ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
  · cases x <;> cases y <;> simp only [regBipartite] at hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private lemma degree_inl_regBipartite {A B d₀ : ℕ} (hB : 0 < B) (hdB : d₀ ≤ B) (u : Fin A) :
    (regBipartite A B d₀).degree (.inl u) = d₀ := by
  rw [degree_inl_eq_card_filter_inr (isBipartiteWith_regBipartite A B d₀) u]
  let r : ℕ := u.val % B
  have hr : r < B := Nat.mod_lt u.val hB
  let e : Fin B ≃ Fin B :=
    { toFun := fun v ↦ ⟨(v.val + B - r) % B, Nat.mod_lt _ hB⟩
      invFun := fun w ↦ ⟨(w.val + r) % B, Nat.mod_lt _ hB⟩
      left_inv := fun v ↦ Fin.ext <| by
        dsimp only
        have hvlt : v.val < B := v.isLt
        by_cases hvr : r ≤ v.val
        · have hvB : v.val + B - r = (v.val - r) + B := by omega
          have hvr_lt : v.val - r < B := by omega
          rw [hvB, Nat.add_mod_right, Nat.mod_eq_of_lt hvr_lt,
            show v.val - r + r = v.val by omega, Nat.mod_eq_of_lt hvlt]
        · have hvB : v.val + B - r < B := by omega
          rw [Nat.mod_eq_of_lt hvB, show v.val + B - r + r = v.val + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
      right_inv := fun w ↦ Fin.ext <| by
        dsimp only
        have hwlt : w.val < B := w.isLt
        by_cases hwr : w.val + r < B
        · rw [Nat.mod_eq_of_lt hwr, show w.val + r + B - r = w.val + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
        · have hwr2 : w.val + r = (w.val + r - B) + B := by omega
          have hwr_lt : w.val + r - B < B := by omega
          rw [hwr2, Nat.add_mod_right, Nat.mod_eq_of_lt hwr_lt,
            show w.val + r - B + B - r = w.val by omega, Nat.mod_eq_of_lt hwlt] }
  have hbij : #(univ.filter fun v : Fin B ↦ (v.val + B - u.val % B) % B < d₀) =
      #(univ.filter fun w : Fin B ↦ w.val < d₀) :=
    card_bij (fun v _ ↦ e v) (fun _ hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) fun w hw ↦
        ⟨e.symm w, mem_filter.mpr ⟨mem_univ _, by
          have hwe : (e (e.symm w)).val = w.val := congrArg Fin.val (e.apply_symm_apply w)
          change (e (e.symm w)).val < d₀
          rw [hwe]
          exact (mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩
  have hfin : #(univ.filter fun w : Fin B ↦ w.val < d₀) = d₀ :=
    (card_bij (fun w hw ↦ (⟨w.val, (mem_filter.mp hw).2⟩ : Fin d₀)) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
        ⟨⟨j.val, j.isLt.trans_le hdB⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩).trans
      (card_fin d₀)
  exact hbij.trans hfin

private lemma bipartiteLeftNorm_regBipartite {A B d₀ : ℕ} (hB : 0 < B) (hdB : d₀ ≤ B)
    (p : ℝ) :
    bipartiteLeftNorm (regBipartite A B d₀) p = (A : ℝ) * (d₀ : ℝ) ^ p := by
  rw [bipartiteLeftNorm_def]
  simp_rw [degree_inl_regBipartite hB hdB]
  rw [sum_const, card_fin, nsmul_eq_mul]

private def eq8SeqDeg : ℕ → ℕ
  | 0 => 2 ^ 756
  | i + 1 => (891 * eq8SeqDeg i) / 1024

private lemma eq8SeqDeg_le_init (i : ℕ) : eq8SeqDeg i ≤ 2 ^ 756 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [eq8SeqDeg]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left 891 ih)).trans
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ (by norm_num : 891 ≤ 1024))).trans_eq
        (Nat.mul_div_right _ (by norm_num)))

private lemma eq8SeqDeg_succ_le_real (i : ℕ) :
    (eq8SeqDeg (i + 1) : ℝ) ≤ (891 / 1024 : ℝ) * (eq8SeqDeg i : ℝ) := by
  rw [eq8SeqDeg]
  have h1 : ((891 * eq8SeqDeg i) / 1024 : ℕ) * 1024 ≤ 891 * eq8SeqDeg i :=
    Nat.div_mul_le_self _ _
  have h1r : ((891 * eq8SeqDeg i) / 1024 : ℕ) * (1024 : ℝ) ≤ 891 * (eq8SeqDeg i : ℝ) := by
    exact_mod_cast h1
  linarith

private lemma eq8SeqDeg_ge_pow_two (i : ℕ) (hi : i ≤ 217) :
    2 ^ (756 - i) ≤ eq8SeqDeg i := by
  induction i with
  | zero => rw [Nat.sub_zero]; exact le_rfl
  | succ i ih =>
    have ih' := ih (by omega)
    rw [eq8SeqDeg]
    have hmul : 2 ^ (756 - (i + 1)) * 1024 ≤ 891 * eq8SeqDeg i := by
      have h512 : 2 ^ (756 - (i + 1)) * 1024 = 2 ^ (756 - i) * 512 := by
        rw [show 756 - i = (756 - (i + 1)) + 1 by omega, pow_succ, mul_assoc]
        ring
      rw [h512]
      calc 2 ^ (756 - i) * 512 ≤ eq8SeqDeg i * 512 := Nat.mul_le_mul_right 512 ih'
        _ ≤ 891 * eq8SeqDeg i := by omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul

private lemma eq8SeqDeg_ge_1781 (i : ℕ) (hi : i ≤ 217) :
    (1781 / 2048 : ℝ) * (eq8SeqDeg i : ℝ) ≤ (eq8SeqDeg (i + 1) : ℝ) := by
  have h2048 : 2048 ≤ eq8SeqDeg i := by
    have h1 := eq8SeqDeg_ge_pow_two i hi
    have h2 : 2 ^ 11 ≤ 2 ^ (756 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (by norm_num : 2048 ≤ 2 ^ 11).trans (h2.trans h1)
  have hdiv : 1781 * eq8SeqDeg i ≤ 2048 * ((891 * eq8SeqDeg i) / 1024) := by
    have hq := Nat.div_add_mod (891 * eq8SeqDeg i) 1024
    have hmod : 891 * eq8SeqDeg i % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
    omega
  have hdivr : (1781 : ℝ) * (eq8SeqDeg i : ℝ) ≤
      (2048 : ℝ) * (((891 * eq8SeqDeg i) / 1024 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  rw [eq8SeqDeg]
  linarith

private lemma two_pow_natCast (e : ℕ) : ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ e := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma two_pow_cast_rpow (e : ℕ) : ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℝ) := by
  rw [Real.rpow_natCast, two_pow_natCast]

private lemma log2_two_pow (e : ℕ) : log2 ((2 ^ e : ℕ) : ℝ) = (e : ℝ) := by
  rw [two_pow_cast_rpow, log2_rpow (by norm_num), log2_two, mul_one]

/-- Explicit counterexample demonstrating that eq. `(8)` (`arXiv-version.tex`, line 1903) with
exponent $(p_* - 1) / \delta$ instead of $2(p_* - 1) / \delta$ does not suffice for
`CLAIM:Zaran-k-ast`: at $\alpha = \beta = 5/8$, $p = 17/16$, $C_p = 100$, $m = 2^{1417}$,
$n = 2^{2048}$, and $k = 217$, there exists a bipartite graph sequence
$G_i[A_i, B_i]$ with $|A_i| = m / 2^i$, $|B_i| = n / 2^i$ satisfying all size,
`PROP:Zaran-general`, step-growth, initial-condition, and eq. `(8)` hypotheses, yet
$k > \frac{2}{\delta} \log_2 \log_2 n = \frac{2816}{13}$. -/
theorem counterexample_zaran_k_ast_eq8_factor_two :
    let α : ℝ := 5 / 8
    let β : ℝ := 5 / 8
    let C_p : ℝ := 100
    let p : ℝ := 17 / 16
    let p_ast : ℝ := 1 / (2 - α - β)
    let δ : ℝ := (1 - p * (2 - α - β)) / 2
    let m : ℕ := 2 ^ 1417
    let n : ℕ := 2 ^ 2048
    let k : ℕ := 217
    α < 1 ∧ β < 1 ∧ 0 < C_p ∧ 1 < p ∧ p < p_ast ∧ 1 ≤ m ∧ 2 ≤ n ∧
      (∃ (a b : Fin (k + 1) → ℕ)
          (G_seq : ∀ i : Fin (k + 1), SimpleGraph (Fin (a i) ⊕ Fin (b i))),
        (∀ i : Fin (k + 1), 1 ≤ a i ∧ 1 ≤ b i) ∧
        (∀ i : Fin (k + 1), (G_seq i).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) ∧
        (∀ i : Fin (k + 1),
          (a i : ℝ) = (m : ℝ) / (2 : ℝ) ^ i.val ∧ (b i : ℝ) = (n : ℝ) / (2 : ℝ) ^ i.val) ∧
        (∀ i : Fin (k + 1), 2 ≤ b i →
          bipartiteLeftNorm (G_seq i) p ≤
            C_p * ((a i : ℝ) ^ (1 - p * (1 - α)) * (b i : ℝ) ^ (p * β) * log2 (b i : ℝ) +
              ((a i : ℝ) + (b i : ℝ) ^ p) * log2 (b i : ℝ))) ∧
        (∀ i : Fin k,
          (2 : ℝ) ^ (δ / 2) *
              (bipartiteLeftNorm (G_seq i.castSucc) p /
                ((a i.castSucc : ℝ) ^ (1 - p * (1 - α)) * (b i.castSucc : ℝ) ^ (p * β))) ≤
            bipartiteLeftNorm (G_seq i.succ) p /
              ((a i.succ : ℝ) ^ (1 - p * (1 - α)) * (b i.succ : ℝ) ^ (p * β))) ∧
        ((max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) + 1) *
            ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) ≤
          bipartiteLeftNorm (G_seq 0) p)) ∧
      (((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ) ≤
        (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) ∧
      ¬ ((k : ℝ) ≤ 2 / δ * log2 (log2 (n : ℝ))) := by
  intro α β C_p p p_ast δ m n k
  let a : Fin (k + 1) → ℕ := fun i ↦ 2 ^ (1417 - i.val)
  let b : Fin (k + 1) → ℕ := fun i ↦ 2 ^ (2048 - i.val)
  let G_seq : ∀ i : Fin (k + 1), SimpleGraph (Fin (a i) ⊕ Fin (b i)) :=
    fun i ↦ regBipartite (a i) (b i) (eq8SeqDeg i.val)
  have hp_ast : p_ast = 4 / 3 := by dsimp only [p_ast, α, β]; norm_num
  have hδ : δ = 13 / 128 := by dsimp only [δ, α, β, p]; norm_num
  have hexp1 : 1 - p * (1 - α) = 77 / 128 := by dsimp only [p, α]; norm_num
  have hexp2 : p * β = 85 / 128 := by dsimp only [p, β]; norm_num
  have hab_pos : ∀ i : Fin (k + 1), 1 ≤ a i ∧ 1 ≤ b i := fun i ↦
    ⟨Nat.one_le_pow _ _ (by norm_num), Nat.one_le_pow _ _ (by norm_num)⟩
  have hsizes : ∀ i : Fin (k + 1),
      (a i : ℝ) = (m : ℝ) / (2 : ℝ) ^ i.val ∧ (b i : ℝ) = (n : ℝ) / (2 : ℝ) ^ i.val := by
    intro i
    have hi : i.val ≤ 217 := by omega
    constructor
    · dsimp only [a, m]
      rw [eq_div_iff (pow_ne_zero _ (by norm_num)), two_pow_natCast, two_pow_natCast,
        ← pow_add, show 1417 - i.val + i.val = 1417 by omega]
    · dsimp only [b, n]
      rw [eq_div_iff (pow_ne_zero _ (by norm_num)), two_pow_natCast, two_pow_natCast,
        ← pow_add, show 2048 - i.val + i.val = 2048 by omega]
  have hd_le_b : ∀ i : Fin (k + 1), eq8SeqDeg i.val ≤ b i := fun i ↦ by
    have hi : i.val ≤ 217 := by omega
    have h1 := eq8SeqDeg_le_init i.val
    have h2 : 2 ^ 756 ≤ 2 ^ (2048 - i.val) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  have hnorm : ∀ i : Fin (k + 1),
      bipartiteLeftNorm (G_seq i) p = (a i : ℝ) * (eq8SeqDeg i.val : ℝ) ^ p := fun i ↦
    bipartiteLeftNorm_regBipartite (hab_pos i).2 (hd_le_b i) p
  let D : Fin (k + 1) → ℝ := fun i ↦
    (a i : ℝ) ^ (1 - p * (1 - α)) * (b i : ℝ) ^ (p * β)
  have hD_pos : ∀ i : Fin (k + 1), 0 < D i := fun i ↦ by
    have ha := (hab_pos i).1; have hb := (hab_pos i).2; positivity
  let Φ : Fin (k + 1) → ℝ := fun i ↦ bipartiteLeftNorm (G_seq i) p / D i
  have hD_val : ∀ i : Fin (k + 1),
      D i = (2 : ℝ) ^ (((283189 : ℝ) - 162 * (i.val : ℝ)) / 128) := by
    intro i
    have hi : i.val ≤ 217 := by omega
    have ha_eq : (a i : ℝ) = (2 : ℝ) ^ ((1417 - i.val : ℕ) : ℝ) := by
      dsimp only [a]; exact two_pow_cast_rpow _
    have hb_eq : (b i : ℝ) = (2 : ℝ) ^ ((2048 - i.val : ℕ) : ℝ) := by
      dsimp only [b]; exact two_pow_cast_rpow _
    have h1417 : ((1417 - i.val : ℕ) : ℝ) = 1417 - (i.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h2048 : ((2048 - i.val : ℕ) : ℝ) = 2048 - (i.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    dsimp only [D]
    rw [hexp1, hexp2, ha_eq, hb_eq, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), h1417, h2048]
    congr 1; ring
  have hΦ_eq : ∀ i : Fin (k + 1),
      Φ i = (eq8SeqDeg i.val : ℝ) ^ p *
        (2 : ℝ) ^ (((34 : ℝ) * (i.val : ℝ) - 101813) / 128) := by
    intro i
    have hi : i.val ≤ 217 := by omega
    have ha_eq : (a i : ℝ) = (2 : ℝ) ^ ((1417 : ℝ) - (i.val : ℝ)) := by
      dsimp only [a]
      rw [two_pow_cast_rpow, Nat.cast_sub (by omega), Nat.cast_ofNat]
    dsimp only [Φ]
    rw [hnorm i, hD_val i, ha_eq, mul_comm ((2 : ℝ) ^ _), mul_div_assoc,
      ← Real.rpow_sub (by norm_num)]
    congr 1; congr 1; ring
  have hΦ0 : Φ 0 = (2 : ℝ) ^ ((1003 : ℝ) / 128) := by
    rw [hΦ_eq 0, Fin.val_zero, Nat.cast_zero]
    have hd0 : (eq8SeqDeg 0 : ℝ) = (2 : ℝ) ^ (756 : ℝ) := by
      rw [eq8SeqDeg, two_pow_cast_rpow]; norm_num
    rw [hd0, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    dsimp only [p]
    rw [show (756 : ℝ) * (17 / 16) + (34 * 0 - 101813) / 128 = 1003 / 128 by ring]
  have hstep : ∀ i : Fin k, (2 : ℝ) ^ (δ / 2) * Φ i.castSucc ≤ Φ i.succ := by
    intro i
    have hi : i.val ≤ 217 := by omega
    have hpow272 : (2 : ℝ) ^ (13 / 256 : ℝ) ≤
        ((1781 / 2048 : ℝ) ^ p) * (2 : ℝ) ^ (17 / 64 : ℝ) := by
      have h1 : (48 / 5 : ℝ) ≤ (1781 / 2048 : ℝ) ^ (68 : ℕ) * (2 : ℝ) ^ (17 : ℕ) := by norm_num
      have h2 : (2 : ℝ) ^ (13 : ℕ) ≤ (48 / 5 : ℝ) ^ (4 : ℕ) := by norm_num
      have h1r' : (48 / 5 : ℝ) ≤ (1781 / 2048 : ℝ) ^ (68 : ℝ) * (2 : ℝ) ^ (17 : ℝ) := by
        rw [show (68 : ℝ) = ((68 : ℕ) : ℝ) by norm_num,
          show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact h1
      have h2r' : (2 : ℝ) ^ (13 : ℝ) ≤ (48 / 5 : ℝ) ^ (4 : ℝ) := by
        rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact h2
      have h1r := Real.rpow_le_rpow (by positivity) h1r' (by positivity : 0 ≤ (1 : ℝ) / 64)
      have h2r := Real.rpow_le_rpow (by positivity) h2r' (by positivity : 0 ≤ (1 : ℝ) / 256)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h2r
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)] at h1r
      have h13 : (13 : ℝ) * (1 / 256) = 13 / 256 := by ring
      have h4 : (4 : ℝ) * (1 / 256) = 1 / 64 := by ring
      have h68 : (68 : ℝ) * (1 / 64) = 17 / 16 := by ring
      have h17 : (17 : ℝ) * (1 / 64) = 17 / 64 := by ring
      rw [h13, h4] at h2r
      rw [h68, h17] at h1r
      exact h2r.trans h1r
    have hstep_d : (1781 / 2048 : ℝ) ^ p * (eq8SeqDeg i.val : ℝ) ^ p ≤
        (eq8SeqDeg (i.val + 1) : ℝ) ^ p := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (eq8SeqDeg_ge_1781 i.val hi) (by positivity)
    rw [hΦ_eq i.castSucc, hΦ_eq i.succ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, hδ]
    have h13_split : (13 / 128 : ℝ) / 2 = 13 / 256 := by ring
    rw [h13_split]
    calc (2 : ℝ) ^ (13 / 256 : ℝ) * ((eq8SeqDeg i.val : ℝ) ^ p *
          (2 : ℝ) ^ ((34 * (i.val : ℝ) - 101813) / 128))
        ≤ ((1781 / 2048 : ℝ) ^ p * (2 : ℝ) ^ (17 / 64 : ℝ)) *
            ((eq8SeqDeg i.val : ℝ) ^ p * (2 : ℝ) ^ ((34 * (i.val : ℝ) - 101813) / 128)) :=
          mul_le_mul_of_nonneg_right hpow272 (by positivity)
      _ = ((1781 / 2048 : ℝ) ^ p * (eq8SeqDeg i.val : ℝ) ^ p) *
            ((2 : ℝ) ^ (17 / 64 : ℝ) * (2 : ℝ) ^ ((34 * (i.val : ℝ) - 101813) / 128)) := by ring
      _ ≤ (eq8SeqDeg (i.val + 1) : ℝ) ^ p *
            ((2 : ℝ) ^ (17 / 64 : ℝ) * (2 : ℝ) ^ ((34 * (i.val : ℝ) - 101813) / 128)) :=
          mul_le_mul_of_nonneg_right hstep_d (by positivity)
      _ = (eq8SeqDeg (i.val + 1) : ℝ) ^ p *
            (2 : ℝ) ^ ((34 * ((i.val : ℝ) + 1) - 101813) / 128) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; congr 1; ring
  have hPhi_upper_step : ∀ (i : ℕ) (i1 : i + 1 < k + 1),
      Φ ⟨i + 1, i1⟩ ≤ (83 / 80 : ℝ) * Φ ⟨i, by omega⟩ := by
    intro i i1
    have h64 : ((891 / 1024 : ℝ) ^ (68 : ℕ) * (2 : ℝ) ^ (17 : ℕ)) ≤ (83 / 80 : ℝ) ^ (64 : ℕ) := by
      norm_num
    have h64' : (891 / 1024 : ℝ) ^ (68 : ℝ) * (2 : ℝ) ^ (17 : ℝ) ≤ (83 / 80 : ℝ) ^ (64 : ℝ) := by
      rw [show (68 : ℝ) = ((68 : ℕ) : ℝ) by norm_num,
        show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
        show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      exact h64
    have hr : (891 / 1024 : ℝ) ^ p * (2 : ℝ) ^ (17 / 64 : ℝ) ≤ (83 / 80 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) h64' (by positivity : 0 ≤ (1 : ℝ) / 64)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
        show (68 : ℝ) * (1 / 64) = 17 / 16 by ring,
        show (17 : ℝ) * (1 / 64) = 17 / 64 by ring,
        show (64 : ℝ) * (1 / 64) = 1 by ring, Real.rpow_one] at h1
      exact h1
    have hstep_d : (eq8SeqDeg (i + 1) : ℝ) ^ p ≤
        (891 / 1024 : ℝ) ^ p * (eq8SeqDeg i : ℝ) ^ p := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (eq8SeqDeg_succ_le_real i) (by positivity)
    rw [hΦ_eq ⟨i + 1, i1⟩, hΦ_eq ⟨i, by omega⟩]
    dsimp only
    rw [Nat.cast_add, Nat.cast_one]
    have hexp_s : (34 * ((i : ℝ) + 1) - 101813) / 128 =
        (17 / 64 : ℝ) + (34 * (i : ℝ) - 101813) / 128 := by ring
    rw [hexp_s, Real.rpow_add (by norm_num)]
    calc (eq8SeqDeg (i + 1) : ℝ) ^ p *
          ((2 : ℝ) ^ (17 / 64 : ℝ) * (2 : ℝ) ^ ((34 * (i : ℝ) - 101813) / 128))
        ≤ ((891 / 1024 : ℝ) ^ p * (eq8SeqDeg i : ℝ) ^ p) *
            ((2 : ℝ) ^ (17 / 64 : ℝ) * (2 : ℝ) ^ ((34 * (i : ℝ) - 101813) / 128)) :=
          mul_le_mul_of_nonneg_right hstep_d (by positivity)
      _ = ((891 / 1024 : ℝ) ^ p * (2 : ℝ) ^ (17 / 64 : ℝ)) *
            ((eq8SeqDeg i : ℝ) ^ p * (2 : ℝ) ^ ((34 * (i : ℝ) - 101813) / 128)) := by ring
      _ ≤ (83 / 80 : ℝ) * ((eq8SeqDeg i : ℝ) ^ p *
            (2 : ℝ) ^ ((34 * (i : ℝ) - 101813) / 128)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
  have hPhi_le_pow : ∀ (i : ℕ) (hi : i ≤ k), Φ ⟨i, by omega⟩ ≤ 229 * (83 / 80 : ℝ) ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      have h31 : (2 : ℝ) ^ (26 : ℕ) ≤ (229 / 128 : ℝ) ^ (31 : ℕ) := by norm_num
      have h31' : (2 : ℝ) ^ (26 : ℝ) ≤ (229 / 128 : ℝ) ^ (31 : ℝ) := by
        rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num,
          show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact h31
      have hroot := Real.rpow_le_rpow (by positivity) h31' (by positivity : 0 ≤ (1 : ℝ) / 31)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
        show (26 : ℝ) * (1 / 31) = 26 / 31 by ring,
        show (31 : ℝ) * (1 / 31) = 1 by ring, Real.rpow_one] at hroot
      have h107 : (2 : ℝ) ^ ((107 : ℝ) / 128) ≤ 229 / 128 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hroot
      have h128 : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
      have h0_bound : (2 : ℝ) ^ ((1003 : ℝ) / 128) ≤ 229 := by
        calc (2 : ℝ) ^ ((1003 : ℝ) / 128)
            = (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ ((107 : ℝ) / 128) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (128 : ℝ) * (229 / 128 : ℝ) := by rw [h128]; gcongr
          _ = 229 := by ring
      rw [pow_zero, mul_one]
      change Φ 0 ≤ 229
      rw [hΦ0]
      exact h0_bound
    | succ i ih =>
      intro hi
      have h1 := hPhi_upper_step i (by omega)
      have h2 := ih (by omega)
      calc Φ ⟨i + 1, by omega⟩ ≤ (83 / 80 : ℝ) * Φ ⟨i, by omega⟩ := h1
        _ ≤ (83 / 80 : ℝ) * (229 * (83 / 80 : ℝ) ^ i) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 229 * (83 / 80 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
  have hGen : ∀ i : Fin (k + 1), 2 ≤ b i →
      bipartiteLeftNorm (G_seq i) p ≤
        C_p * ((a i : ℝ) ^ (1 - p * (1 - α)) * (b i : ℝ) ^ (p * β) * log2 (b i : ℝ) +
          ((a i : ℝ) + (b i : ℝ) ^ p) * log2 (b i : ℝ)) := by
    intro i hb2
    have hlog_b : log2 (b i : ℝ) = (2048 - i.val : ℝ) := by
      dsimp only [b]; rw [log2_two_pow, Nat.cast_sub (by omega)]; norm_num
    have hlog_nn : 0 ≤ log2 (b i : ℝ) := zero_le_one.trans (log2_ge_one_of_two_le hb2)
    have hnorm_D : bipartiteLeftNorm (G_seq i) p = Φ i * D i := by
      dsimp only [Φ]; exact (div_mul_cancel₀ _ (hD_pos i).ne').symm
    by_cases hi180 : i.val < 180
    · have hPhi_179 : Φ i ≤ 100 * (2048 - i.val : ℝ) := by
        have h1 := hPhi_le_pow i.val (by omega)
        have hpow_179 : (83 / 80 : ℝ) ^ i.val ≤ (83 / 80 : ℝ) ^ 179 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hnum : (229 : ℝ) * (83 / 80 : ℝ) ^ 179 ≤ 100 * (2048 - 179 : ℝ) := by norm_num
        have hi_le : (i.val : ℝ) ≤ 179 := by exact_mod_cast (by omega : i.val ≤ 179)
        linarith [mul_le_mul_of_nonneg_left hpow_179 (by norm_num : (0 : ℝ) ≤ 229)]
      rw [hnorm_D]
      have hterm1 : Φ i * D i ≤ C_p * (D i * log2 (b i : ℝ)) := by
        rw [hlog_b]
        calc Φ i * D i ≤ (100 * (2048 - i.val : ℝ)) * D i :=
              mul_le_mul_of_nonneg_right hPhi_179 (hD_pos i).le
          _ = C_p * (D i * (2048 - i.val : ℝ)) := by dsimp only [C_p]; ring
      have hrest_nn : 0 ≤ C_p * (((a i : ℝ) + (b i : ℝ) ^ p) * log2 (b i : ℝ)) := by positivity
      dsimp only [D] at hterm1
      linarith
    · have hi_ge : 180 ≤ i.val := by omega
      have hratio_decr : ∀ (j : ℕ) (_ : 180 ≤ j) (hjk : j < k),
          bipartiteLeftNorm (G_seq ⟨j + 1, by omega⟩) p / (b ⟨j + 1, by omega⟩ : ℝ) ^ p ≤
            bipartiteLeftNorm (G_seq ⟨j, by omega⟩) p / (b ⟨j, by omega⟩ : ℝ) ^ p := by
        intro j _ hjk
        have h891 : (891 : ℝ) ^ (17 : ℕ) ≤ (2 : ℝ) ^ (167 : ℕ) := by norm_num
        have h891' : (891 : ℝ) ^ (17 : ℝ) ≤ (2 : ℝ) ^ (167 : ℝ) := by
          rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
            show (167 : ℝ) = ((167 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          exact h891
        have hstep_p : (1 / 2 : ℝ) * ((891 / 1024 : ℝ) * 2) ^ p ≤ 1 := by
          have h1 : (891 : ℝ) ^ p ≤ (2 : ℝ) ^ ((167 : ℝ) / 16) := by
            have hpow := Real.rpow_le_rpow (by positivity) h891' (by positivity : 0 ≤ (1 : ℝ) / 16)
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              show (17 : ℝ) * (1 / 16) = 17 / 16 by ring,
              show (167 : ℝ) * (1 / 16) = 167 / 16 by ring] at hpow
            exact hpow
          have h2 : ((891 / 1024 : ℝ) * 2) ^ p = (891 : ℝ) ^ p / (2 : ℝ) ^ (9 * p) := by
            rw [show (891 / 1024 : ℝ) * 2 = 891 / 2 ^ (9 : ℕ) by norm_num,
              Real.div_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) 9, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
          rw [h2, show (1 / 2 : ℝ) * ((891 : ℝ) ^ p / (2 : ℝ) ^ (9 * p)) =
            (891 : ℝ) ^ p * ((2 : ℝ) ^ (9 * p) * 2)⁻¹ by ring]
          have h2pow : (2 : ℝ) ^ ((167 : ℝ) / 16) ≤ (2 : ℝ) ^ (9 * p) * 2 := by
            conv_rhs => arg 2; rw [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [p]; norm_num)
          exact mul_inv_le_one_of_le₀ (h1.trans h2pow) (by positivity)
        have hsub_a : (a ⟨j + 1, by omega⟩ : ℝ) = (a ⟨j, by omega⟩ : ℝ) / 2 := by
          rw [(hsizes ⟨j + 1, by omega⟩).1, (hsizes ⟨j, by omega⟩).1, Fin.val_mk, Fin.val_mk,
            pow_succ, ← div_div]
        have hsub_b : (b ⟨j + 1, by omega⟩ : ℝ) = (b ⟨j, by omega⟩ : ℝ) / 2 := by
          rw [(hsizes ⟨j + 1, by omega⟩).2, (hsizes ⟨j, by omega⟩).2, Fin.val_mk, Fin.val_mk,
            pow_succ, ← div_div]
        rw [hnorm ⟨j + 1, by omega⟩, hnorm ⟨j, by omega⟩, hsub_a, hsub_b,
          Real.div_rpow (Nat.cast_nonneg _) (by norm_num),
          div_div_eq_mul_div,
          show ((a ⟨j, by omega⟩ : ℝ) / 2 * (eq8SeqDeg (Fin.val ⟨j + 1, by omega⟩) : ℝ) ^ p) *
              (2 : ℝ) ^ p =
            (1 / 2 : ℝ) * (a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg (j + 1) : ℝ) ^ p *
              (2 : ℝ) ^ p by dsimp only; ring]
        have h_num : (1 / 2 : ℝ) * (a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg (j + 1) : ℝ) ^ p *
            (2 : ℝ) ^ p ≤ (a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg j : ℝ) ^ p := by
          have hd_pow : (eq8SeqDeg (j + 1) : ℝ) ^ p ≤
              (891 / 1024 : ℝ) ^ p * (eq8SeqDeg j : ℝ) ^ p := by
            rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (eq8SeqDeg_succ_le_real j) (by positivity)
          calc (1 / 2 : ℝ) * (a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg (j + 1) : ℝ) ^ p * (2 : ℝ) ^ p
              ≤ (1 / 2 : ℝ) * (a ⟨j, by omega⟩ : ℝ) *
                  ((891 / 1024 : ℝ) ^ p * (eq8SeqDeg j : ℝ) ^ p) * (2 : ℝ) ^ p := by gcongr
            _ = ((1 / 2 : ℝ) * ((891 / 1024 : ℝ) * 2) ^ p) *
                  ((a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg j : ℝ) ^ p) := by
                rw [Real.mul_rpow (by positivity) (by norm_num)]; ring
            _ ≤ 1 * ((a ⟨j, by omega⟩ : ℝ) * (eq8SeqDeg j : ℝ) ^ p) :=
                mul_le_mul_of_nonneg_right hstep_p (by positivity)
            _ = _ := one_mul _
        exact div_le_div_of_nonneg_right h_num (by positivity)
      have hratio_le_180 : ∀ (j : ℕ) (hj180 : 180 ≤ j) (hj : j ≤ k),
          bipartiteLeftNorm (G_seq ⟨j, by omega⟩) p / (b ⟨j, by omega⟩ : ℝ) ^ p ≤
            bipartiteLeftNorm (G_seq ⟨180, by omega⟩) p / (b ⟨180, by omega⟩ : ℝ) ^ p := by
        intro j hj180 hj_k
        induction j with
        | zero => omega
        | succ j ih =>
          rcases Nat.eq_or_lt_of_le hj180 with h_eq | h_lt
          · rw [show (⟨j + 1, by omega⟩ : Fin (k + 1)) = ⟨180, by omega⟩ from Fin.ext h_eq.symm]
          · exact (hratio_decr j (by omega) (by omega)).trans (ih (by omega) (by omega))
      have hD_le_b180 : D ⟨180, by omega⟩ ≤ (b ⟨180, by omega⟩ : ℝ) ^ p := by
        have hb180 : (b ⟨180, by omega⟩ : ℝ) ^ p =
            (2 : ℝ) ^ ((254048 : ℝ) / 128) := by
          have hb_eq : (b ⟨180, by omega⟩ : ℝ) = (2 : ℝ) ^ (1868 : ℝ) := by
            dsimp only [b]
            rw [two_pow_cast_rpow, Nat.cast_sub (by omega)]
            congr 1; norm_num
          rw [hb_eq, ← Real.rpow_mul (by norm_num)]
          congr 1; dsimp only [p]; norm_num
        rw [hD_val ⟨180, by omega⟩, hb180, Fin.val_mk]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hPhi_180 : Φ ⟨180, by omega⟩ ≤ 100 * (2048 - 217 : ℝ) := by
        have h1 := hPhi_le_pow 180 (by omega)
        have hnum : (229 : ℝ) * (83 / 80 : ℝ) ^ 180 ≤ 100 * (2048 - 217 : ℝ) := by norm_num
        exact h1.trans hnum
      have hnorm_b180 :
          bipartiteLeftNorm (G_seq ⟨180, by omega⟩) p / (b ⟨180, by omega⟩ : ℝ) ^ p ≤
            C_p * log2 (b i : ℝ) := by
        have hb180_pos : (0 : ℝ) < (b ⟨180, by omega⟩ : ℝ) ^ p := by positivity
        rw [div_le_iff₀ hb180_pos]
        have hnorm180 : bipartiteLeftNorm (G_seq ⟨180, by omega⟩) p =
            Φ ⟨180, by omega⟩ * D ⟨180, by omega⟩ := by
          dsimp only [Φ]; exact (div_mul_cancel₀ _ (hD_pos _).ne').symm
        calc bipartiteLeftNorm (G_seq ⟨180, by omega⟩) p
            = Φ ⟨180, by omega⟩ * D ⟨180, by omega⟩ := hnorm180
          _ ≤ (100 * (2048 - 217 : ℝ)) * (b ⟨180, by omega⟩ : ℝ) ^ p :=
              mul_le_mul hPhi_180 hD_le_b180 (hD_pos _).le (by norm_num)
          _ ≤ (C_p * log2 (b i : ℝ)) * (b ⟨180, by omega⟩ : ℝ) ^ p := by
              rw [hlog_b]
              have hbi : (2048 - 217 : ℝ) ≤ 2048 - (i.val : ℝ) := by
                have : (i.val : ℝ) ≤ 217 := by exact_mod_cast (by omega : i.val ≤ 217)
                linarith
              dsimp only [C_p]; gcongr
      have hbi_pos : (0 : ℝ) < (b i : ℝ) ^ p := by positivity
      have hnorm_bi : bipartiteLeftNorm (G_seq i) p ≤
          C_p * ((b i : ℝ) ^ p * log2 (b i : ℝ)) := by
        have h1 := (hratio_le_180 i.val hi_ge (by omega)).trans hnorm_b180
        rw [div_le_iff₀ hbi_pos] at h1
        exact h1.trans_eq (by ring)
      have hrem_nn : 0 ≤ C_p * (D i * log2 (b i : ℝ) + (a i : ℝ) * log2 (b i : ℝ)) := by
        positivity
      dsimp only [D] at hrem_nn
      linarith
  have h0 :
      (max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) + 1) *
          ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) ≤
        bipartiteLeftNorm (G_seq 0) p := by
    have h2_c : (2 : ℝ) ^ (p_ast - 1) ≤ 126 / 100 := by
      have h1 : (2 : ℝ) ≤ (126 / 100 : ℝ) ^ (3 : ℕ) := by norm_num
      have h1' : (2 : ℝ) ^ (1 : ℝ) ≤ (126 / 100 : ℝ) ^ (3 : ℝ) := by
        rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1
      have h2 := Real.rpow_le_rpow (by positivity) h1' (by positivity : 0 ≤ (1 : ℝ) / 3)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
        show (3 : ℝ) * (1 / 3) = 1 by ring, Real.rpow_one] at h2
      rwa [hp_ast, show (4 / 3 : ℝ) - 1 = 1 * (1 / 3) by ring]
    have hC_le : max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) + 1 ≤ 227 := by
      have hmax : max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) ≤ 226 := by
        refine max_le (h2_c.trans (by norm_num)) ?_
        calc C_p * (1 + (2 : ℝ) ^ (p_ast - 1))
            ≤ 100 * (1 + 126 / 100) := by dsimp only [C_p]; gcongr
          _ = 226 := by norm_num
      linarith
    have h227_le : (227 : ℝ) ≤ (2 : ℝ) ^ ((1003 : ℝ) / 128) := by
      have h6 : (227 / 128 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h6' : (227 / 128 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact h6
      have hroot := Real.rpow_le_rpow (by positivity) h6' (by positivity : 0 ≤ (1 : ℝ) / 6)
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
        show (6 : ℝ) * (1 / 6) = 1 by ring, Real.rpow_one] at hroot
      have h56 : (227 / 128 : ℝ) ≤ (2 : ℝ) ^ ((107 : ℝ) / 128) :=
        hroot.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have h128 : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
      calc (227 : ℝ) = (2 : ℝ) ^ (7 : ℝ) * (227 / 128 : ℝ) := by rw [h128]; ring
        _ ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ ((107 : ℝ) / 128) := by gcongr
        _ = (2 : ℝ) ^ ((1003 : ℝ) / 128) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hD0_eq : (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) = D 0 := by
      dsimp only [D, a, b]
      rw [Fin.val_zero, Nat.sub_zero]
    have hnorm0 : bipartiteLeftNorm (G_seq 0) p = Φ 0 * D 0 := by
      dsimp only [Φ]; exact (div_mul_cancel₀ _ (hD_pos 0).ne').symm
    rw [hD0_eq, hnorm0, hΦ0]
    exact mul_le_mul_of_nonneg_right (hC_le.trans h227_le) (hD_pos 0).le
  have hassum : ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ) ≤
      (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) := by
    have hlog_n : log2 (n : ℝ) = (2048 : ℝ) := by dsimp only [n]; rw [log2_two_pow]; norm_num
    have hexp_eq : (p_ast - 1) / δ = 128 / 39 := by rw [hp_ast, hδ]; norm_num
    have hmn_le : (m : ℝ) + (n : ℝ) ^ p ≤ (2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ) := by
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ (1417 : ℝ) := by
        dsimp only [m]; rw [two_pow_cast_rpow]; norm_num
      have hnp_eq : (n : ℝ) ^ p = (2 : ℝ) ^ (2176 : ℝ) := by
        have hn_eq : (n : ℝ) = (2 : ℝ) ^ (2048 : ℝ) := by
          dsimp only [n]; rw [two_pow_cast_rpow]; norm_num
        rw [hn_eq, ← Real.rpow_mul (by norm_num)]; congr 1; dsimp only [p]; norm_num
      have hm_le : (2 : ℝ) ^ (1417 : ℝ) ≤ (1 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ) := by
        have h2048 : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by norm_num
        have hadd : (2 : ℝ) ^ (1428 : ℝ) ≤ (2 : ℝ) ^ (2176 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc (2 : ℝ) ^ (1417 : ℝ)
            = (1 / 2048 : ℝ) * ((2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (1417 : ℝ)) := by
              rw [← h2048]; ring
          _ = (1 / 2048 : ℝ) * (2 : ℝ) ^ (1428 : ℝ) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
          _ ≤ (1 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ) := by gcongr
      calc (m : ℝ) + (n : ℝ) ^ p
          = (2 : ℝ) ^ (1417 : ℝ) + (2 : ℝ) ^ (2176 : ℝ) := by rw [hm_eq, hnp_eq]
        _ ≤ (1 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ) + (2 : ℝ) ^ (2176 : ℝ) := by gcongr
        _ = (2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ) := by ring
    have hD0_val : (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) =
        (2 : ℝ) ^ ((283189 : ℝ) / 128) := by
      have hD0_eq : (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) = D 0 := by
        dsimp only [D, a, b]
        rw [Fin.val_zero, Nat.sub_zero]
      have h0d := hD_val 0
      rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h0d
      rw [hD0_eq]
      exact h0d
    have h2048_split : (2048 : ℝ) ^ (128 / 39 : ℝ) =
        (2 : ℝ) ^ (1408 / 39 : ℝ) := by
      have : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpow39 : ((2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℕ)) ^ (128 * 39 : ℕ) *
        (2 : ℝ) ^ (1408 * 128 : ℕ) ≤ (2 : ℝ) ^ (283189 * 39 : ℕ) := by
      have h98_5 : (9 / 8 : ℝ) ^ (5 : ℕ) ≤ 2 := by norm_num
      have h1 : ((2049 / 2048 : ℝ)) ^ (4992 : ℕ) ≤ (2 : ℝ) ^ (999 : ℕ) := by
        calc ((2049 / 2048 : ℝ)) ^ (4992 : ℕ)
            ≤ (9 / 8 : ℝ) ^ (4992 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ (9 / 8 : ℝ) ^ (4995 : ℕ) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((9 / 8 : ℝ) ^ (5 : ℕ)) ^ (999 : ℕ) := by rw [← pow_mul]
          _ ≤ (2 : ℝ) ^ (999 : ℕ) :=
              pow_le_pow_left₀ (by positivity) h98_5 _
      have h2 : (2 : ℝ) ^ (2176 * 4992 + 1408 * 128 + 999 : ℕ) ≤
          (2 : ℝ) ^ (283189 * 39 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℕ)) ^ (128 * 39 : ℕ) *
            (2 : ℝ) ^ (1408 * 128 : ℕ)
          = (2049 / 2048 : ℝ) ^ (4992 : ℕ) *
              ((2 : ℝ) ^ (2176 * 4992 : ℕ) * (2 : ℝ) ^ (1408 * 128 : ℕ)) := by
            rw [mul_pow, ← pow_mul, show (128 * 39 : ℕ) = 4992 by norm_num, mul_assoc]
        _ ≤ (2 : ℝ) ^ (999 : ℕ) *
              ((2 : ℝ) ^ (2176 * 4992 : ℕ) * (2 : ℝ) ^ (1408 * 128 : ℕ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (2176 * 4992 + 1408 * 128 + 999 : ℕ) := by
            rw [← pow_add, ← pow_add, add_comm 999]
        _ ≤ (2 : ℝ) ^ (283189 * 39 : ℕ) := h2
    have hroot : ((2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ)) * (2 : ℝ) ^ (1408 / 39 : ℝ) ≤
        (2 : ℝ) ^ ((283189 : ℝ) / 128) := by
      have h2176 : (2 : ℝ) ^ (2176 : ℝ) = (2 : ℝ) ^ (2176 : ℕ) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat]
      have hpow_r : (((2049 / 2048 : ℝ) * (2 : ℝ) ^ (2176 : ℝ)) *
            (2 : ℝ) ^ (1408 / 39 : ℝ)) ^ ((128 * 39 : ℕ) : ℝ) ≤
          ((2 : ℝ) ^ ((283189 : ℝ) / 128)) ^ ((128 * 39 : ℕ) : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          Real.rpow_natCast, h2176]
        have hexp1' : (1408 / 39 : ℝ) * ((128 * 39 : ℕ) : ℝ) = ((1408 * 128 : ℕ) : ℝ) := by
          push_cast; ring
        have hexp2' : ((283189 : ℝ) / 128) * ((128 * 39 : ℕ) : ℝ) = ((283189 * 39 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp1', hexp2', Real.rpow_natCast, Real.rpow_natCast]
        exact hpow39
      have h2_le :=
        Real.rpow_le_rpow (by positivity) hpow_r (by positivity : 0 ≤ (1 : ℝ) / (128 * 39))
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        show ((128 * 39 : ℕ) : ℝ) * (1 / (128 * 39)) = 1 by push_cast; ring,
        Real.rpow_one, Real.rpow_one] at h2_le
      exact h2_le
    rw [hlog_n, hexp_eq, h2048_split, hD0_val]
    exact (mul_le_mul_of_nonneg_right hmn_le (by positivity)).trans hroot
  have hnot_k : ¬ ((k : ℝ) ≤ 2 / δ * log2 (log2 (n : ℝ))) := by
    have hlog_n : log2 (n : ℝ) = ((2 ^ 11 : ℕ) : ℝ) := by
      dsimp only [n]; rw [log2_two_pow]; norm_num
    rw [hlog_n, log2_two_pow, hδ]
    dsimp only [k]
    norm_num
  exact ⟨by dsimp only [α]; norm_num, by dsimp only [β]; norm_num, by dsimp only [C_p]; norm_num,
    by dsimp only [p]; norm_num, by dsimp only [p]; rw [hp_ast]; norm_num,
    (by have h1m : ∀ e : ℕ, 1 ≤ 2 ^ e := fun _ ↦ Nat.one_le_two_pow; exact h1m 1417),
    (by have h2n : ∀ e : ℕ, e ≠ 0 → 2 ≤ 2 ^ e := fun _ he ↦ Nat.le_self_pow he 2
        exact h2n 2048 (by omega)),
    ⟨a, b, G_seq, hab_pos, fun i ↦ isBipartiteWith_regBipartite (a i) (b i) (eq8SeqDeg i.val),
      hsizes, hGen, hstep, h0⟩,
    hassum, hnot_k⟩

/-- Counterexample showing `THM:Zaran-threshold` requires $1 < p$ in the super-threshold regime:
for $F = K_{1, 2}$ (`completeBipartiteGraph (Fin 1) (Fin 2)`), $\alpha = \beta = 1/4$ gives
$p_* = 2/3 < 1$, and $Z(m, n, F) \le m \le m^{1/4} n^{1/4} + n + m$, yet at $p = 1 > p_*$ the
$1$-regular matching satisfies $Z_{1, \mathrm{left}}(n, n, F) \ge n$, whereas
$\mathrm{leftActiveCount}(F) - 1 = 0$. -/
theorem counterexample_zaran_threshold_p_le_one :
    let F : SimpleGraph (Fin 1 ⊕ Fin 2) := completeBipartiteGraph (Fin 1) (Fin 2)
    let p_ast : ℝ := 1 / (2 - (1 / 4 : ℝ) - (1 / 4 : ℝ))
    F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      F ≠ ⊥ ∧
      p_ast < 1 ∧
      leftActiveCount F = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (bipartiteZarankiewicz m n F : ℝ) ≤
          1 * ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) + (m : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ bipartiteZarankiewiczLeft n n F 1) ∧
      ¬ (∃ f g : ℕ → ℝ,
        (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) ∧
        (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 : ℝ)) ∧
        ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
          bipartiteZarankiewiczLeft m n F 1 ≤
            ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 : ℝ) + f n + g m) := by
  intro F p_ast
  have hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 1) (Fin 2)
  have hne : F ≠ ⊥ := by
    intro h; have hadj : F.Adj (.inl 0) (.inr 0) := by simp [F]
    rw [h] at hadj; exact hadj
  have hleft : leftActiveCount F = 1 := by
    classical
    rw [leftActiveCount_def]
    have huniv : (univ.filter fun w₁ : Fin 1 ↦ 0 < F.degree (.inl w₁)) = univ := by
      ext w₁
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [← F.card_neighborFinset_eq_degree, card_pos]
      exact ⟨.inr 0, (F.mem_neighborFinset _ _).mpr (by simp [F])⟩
    rw [huniv, card_univ, Fintype.card_fin]
  have hdeg_le1 : ∀ {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
      ¬ HasBipartiteOrderedCopy F G → ∀ u : Fin m, G.degree (.inl u) ≤ 1 := by
    intro m n G _ hbipG hfree u
    by_contra! hgt
    rw [degree_inl_eq_card_filter_inr hbipG] at hgt
    obtain ⟨v₀, hv₀, v₁, hv₁, hvne⟩ := Finset.one_lt_card.mp hgt
    have hv₀' := (mem_filter.mp hv₀).2
    have hv₁' := (mem_filter.mp hv₁).2
    let f₁ : Fin 1 ↪ Fin m := ⟨fun _ ↦ u, fun x y _ ↦ Subsingleton.elim x y⟩
    let f₂ : Fin 2 ↪ Fin n :=
      ⟨fun j ↦ match j.val with | 0 => v₀ | _ => v₁, fun x y hxy ↦ by
        rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
        · rfl
        · exact absurd hxy hvne
        · exact absurd hxy.symm hvne
        · rfl⟩
    refine hfree (hasBipartiteOrderedCopy_iff.mpr ⟨f₁, f₂, fun x y hadj ↦ ?_⟩)
    rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
    · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbipF x₁ y₁ hadj)
    · rcases fin2_cases y₂ with rfl | rfl
      · exact hv₀'
      · exact hv₁'
    · rcases fin2_cases x₂ with rfl | rfl
      · exact hv₀'.symm
      · exact hv₁'.symm
    · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbipF x₂ y₂ hadj)
  have hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        1 * ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) + (m : ℝ)) := by
    intro m n hm hn
    have hnat : bipartiteZarankiewicz m n F ≤ m := by
      refine bipartiteZarankiewicz_le_of_forall fun G _ hbipG hfree ↦ ?_
      rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).1]
      calc ∑ u : Fin m, G.degree (.inl u) ≤ ∑ _ : Fin m, 1 :=
            sum_le_sum fun u _ ↦ hdeg_le1 hbipG hfree u
        _ = m := by simp
    have hr : (bipartiteZarankiewicz m n F : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) (1 / 4 : ℝ),
      Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 4 : ℝ),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hmatch_free : ∀ n : ℕ, 1 ≤ n → ¬ HasBipartiteOrderedCopy F (regBipartite n n 1) := by
    intro n hn hord
    rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, f₂, hadj⟩
    have ha0 : (regBipartite n n 1).Adj (.inl (f₁ 0)) (.inr (f₂ 0)) :=
      hadj (.inl 0) (.inr 0) (by simp [F])
    have ha1 : (regBipartite n n 1).Adj (.inl (f₁ 0)) (.inr (f₂ 1)) :=
      hadj (.inl 0) (.inr 1) (by simp [F])
    have hne_v : f₂ 0 ≠ f₂ 1 := f₂.injective.ne (by decide)
    have hm_eq : ∀ v : Fin n, (regBipartite n n 1).Adj (.inl (f₁ 0)) (.inr v) →
        v.val = (f₁ 0).val % n := by
      intro v hv
      have h0 : (v.val + n - (f₁ 0).val % n) % n = 0 := Nat.lt_one_iff.mp hv
      have hmod_lt : (f₁ 0).val % n < n := Nat.mod_lt _ hn
      have hv_lt : v.val < n := v.isLt
      by_cases hle : (f₁ 0).val % n ≤ v.val
      · rw [show v.val + n - (f₁ 0).val % n = (v.val - (f₁ 0).val % n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
    exact hne_v (Fin.ext ((hm_eq _ ha0).trans (hm_eq _ ha1).symm))
  have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ bipartiteZarankiewiczLeft n n F 1 := fun n hn ↦ by
    have hnorm := bipartiteLeftNorm_regBipartite hn hn 1 (A := n)
    rw [Real.rpow_one, Nat.cast_one, mul_one] at hnorm
    exact hnorm ▸ bipartiteLeftNorm_le_bipartiteZarankiewiczLeft
      (isBipartiteWith_regBipartite n n 1) (hmatch_free n hn) 1
  refine ⟨hbipF, hne, by dsimp only [p_ast]; norm_num, hleft, hZ, hge, ?_⟩
  rintro ⟨f, g, hf, hg, hbound⟩
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (hf.bound (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨Ng, hNg⟩ := eventually_atTop.mp (hg.bound (by norm_num : (0 : ℝ) < 1 / 4))
  let N := max 1 (max Nf Ng)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfN := hNf N ((le_max_left _ _).trans (le_max_right _ _))
  have hgN := hNg N ((le_max_right _ _).trans (le_max_right _ _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le 1), Real.rpow_one] at hfN hgN
  have hf_le : f N ≤ (1 / 4 : ℝ) * (N : ℝ) := (le_abs_self (f N)).trans hfN
  have hg_le : g N ≤ (1 / 4 : ℝ) * (N : ℝ) := (le_abs_self (g N)).trans hgN
  have hup := hbound N N hN1 hN1
  rw [hleft, Real.rpow_one, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add] at hup
  have hlow := hge N hN1
  linarith

/-- Counterexample showing `THM:Zaran-threshold` requires $1 \le p$ in the critical regime
$p = p_*$: for $F = K_{2, 1}$ (`completeBipartiteGraph (Fin 2) (Fin 1)`), $\alpha = \beta = 1/4$
$p_* = 2/3 < 1$ and $Z(m, n, F) \le n$, yet disjoint $m$-stars on $n = m^2$ yield
$Z_{2/3, \mathrm{left}}(m, m^2, F) \ge m^{5/3}$, exceeding $C_F (m^{5/6} + m + m^{4/3}) \log_2(m^2)$
for large $m$. -/
theorem counterexample_zaran_threshold_critical_p_lt_one :
    let F : SimpleGraph (Fin 2 ⊕ Fin 1) := completeBipartiteGraph (Fin 2) (Fin 1)
    let α : ℝ := 1 / 4
    let β : ℝ := 1 / 4
    let p_ast : ℝ := 1 / (2 - α - β)
    F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      F ≠ ⊥ ∧
      p_ast = 2 / 3 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (bipartiteZarankiewicz m n F : ℝ) ≤
          1 * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))) ∧
      (∀ m : ℕ, 2 ≤ m →
        (m : ℝ) ^ (5 / 3 : ℝ) ≤ bipartiteZarankiewiczLeft m (m ^ 2) F p_ast) ∧
      ¬ (∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
        bipartiteZarankiewiczLeft m n F p_ast ≤
          C_F * ((m : ℝ) ^ (1 - p_ast * (1 - α)) * (n : ℝ) ^ (p_ast * β) +
            (m : ℝ) + (n : ℝ) ^ p_ast) * log2 (n : ℝ)) := by
  intro F α β p_ast
  have hp_ast : p_ast = 2 / 3 := by dsimp only [p_ast, α, β]; norm_num
  have hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 1)
  have hne : F ≠ ⊥ := by
    intro h; have hadj : F.Adj (.inl 0) (.inr 0) := by simp [F]
    rw [h] at hadj; exact hadj
  have hdeg_le1 : ∀ {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
      ¬ HasBipartiteOrderedCopy F G → ∀ v : Fin n, G.degree (.inr v) ≤ 1 := by
    intro m n G _ hbipG hfree v
    by_contra! hgt
    rw [degree_inr_eq_card_filter_inl hbipG] at hgt
    obtain ⟨u₀, hu₀, u₁, hu₁, hune⟩ := Finset.one_lt_card.mp hgt
    have hu₀' := (mem_filter.mp hu₀).2
    have hu₁' := (mem_filter.mp hu₁).2
    let f₁ : Fin 2 ↪ Fin m :=
      ⟨fun i ↦ match i.val with | 0 => u₀ | _ => u₁, fun x y hxy ↦ by
        rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
        · rfl
        · exact absurd hxy hune
        · exact absurd hxy.symm hune
        · rfl⟩
    let f₂ : Fin 1 ↪ Fin n := ⟨fun _ ↦ v, fun x y _ ↦ Subsingleton.elim x y⟩
    refine hfree (hasBipartiteOrderedCopy_iff.mpr ⟨f₁, f₂, fun x y hadj ↦ ?_⟩)
    rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
    · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbipF x₁ y₁ hadj)
    · rcases fin2_cases x₁ with rfl | rfl
      · exact hu₀'
      · exact hu₁'
    · rcases fin2_cases y₁ with rfl | rfl
      · exact hu₀'.symm
      · exact hu₁'.symm
    · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbipF x₂ y₂ hadj)
  have hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        1 * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ)) := by
    intro m n hm hn
    have hnat : bipartiteZarankiewicz m n F ≤ n := by
      refine bipartiteZarankiewicz_le_of_forall fun G _ hbipG hfree ↦ ?_
      rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).2]
      calc ∑ v : Fin n, G.degree (.inr v) ≤ ∑ _ : Fin n, 1 :=
            sum_le_sum fun v _ ↦ hdeg_le1 hbipG hfree v
        _ = n := by simp
    have hr : (bipartiteZarankiewicz m n F : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) α, Real.rpow_nonneg (Nat.cast_nonneg n) β,
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hge : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ (5 / 3 : ℝ) ≤ bipartiteZarankiewiczLeft m (m ^ 2) F p_ast := by
    intro m hm
    let G := starBlockBipartite m
    have hbipG := isBipartiteWith_starBlockBipartite m
    have hfree : ¬ HasBipartiteOrderedCopy F G := by
      intro hord
      rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, f₂, hadj⟩
      have h0 : G.Adj (.inl (f₁ 0)) (.inr (f₂ 0)) := hadj (.inl 0) (.inr 0) (by simp [F])
      have h1 : G.Adj (.inl (f₁ 1)) (.inr (f₂ 0)) := hadj (.inl 1) (.inr 0) (by simp [F])
      have heq0 : (f₂ 0).val / m = (f₁ 0).val := h0
      have heq1 : (f₂ 0).val / m = (f₁ 1).val := h1
      exact f₁.injective.ne (by decide : (0 : Fin 2) ≠ 1) (Fin.ext (heq0.symm.trans heq1))
    have hdeg_m : ∀ u : Fin m, G.degree (.inl u) = m := fun u ↦ by
      rw [degree_inl_eq_card_filter_inr hbipG u]
      refine (card_bij (fun v hv ↦ (⟨v.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
        (fun _ _ ↦ mem_univ _) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_) fun j _ ↦ ?_).trans (card_fin m)
      · have h1 : v₁.val / m = u.val := (mem_filter.mp hv₁).2
        have h2 : v₂.val / m = u.val := (mem_filter.mp hv₂).2
        have hmod : v₁.val % m = v₂.val % m := congrArg Fin.val hEq
        exact Fin.ext (calc
          v₁.val = m * (v₁.val / m) + v₁.val % m := (Nat.div_add_mod v₁.val m).symm
          _ = m * (v₂.val / m) + v₂.val % m := by rw [h1, h2, hmod]
          _ = v₂.val := Nat.div_add_mod v₂.val m)
      · have hlt : u.val * m + j.val < m ^ 2 := calc
          u.val * m + j.val < u.val * m + m := by omega
          _ = (u.val + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m u.isLt
          _ = m ^ 2 := (sq m).symm
        refine ⟨⟨u.val * m + j.val, hlt⟩,
          mem_filter.mpr ⟨mem_univ _, show (u.val * m + j.val) / m = u.val by
            rw [mul_comm u.val m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]⟩,
          Fin.ext ?_⟩
        change (u.val * m + j.val) % m = j.val
        rw [mul_comm u.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hnorm : bipartiteLeftNorm G p_ast = (m : ℝ) ^ (5 / 3 : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [bipartiteLeftNorm_def]
      simp_rw [hdeg_m]
      rw [sum_const, card_fin, nsmul_eq_mul, hp_ast]
      conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      norm_num
    exact hnorm ▸ bipartiteLeftNorm_le_bipartiteZarankiewiczLeft hbipG hfree p_ast
  refine ⟨hbipF, hne, hp_ast, hZ, hge, ?_⟩
  rintro ⟨C_F, hCF, hbound⟩
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound
    (by positivity : 0 < Real.log 2 / (12 * C_F + 1))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hlo
  let m : ℕ := max 2 ⌈R⌉₊
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmR : R ≤ (m : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 2 ⌈R⌉₊)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn2 : 2 ≤ m ^ 2 := hm2.trans (le_self_pow₀ (by omega) (by norm_num : 2 ≠ 0))
  have hup := hbound m (m ^ 2) (by omega) hn2
  have hlow := hge m hm2
  have hmn2 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, Nat.cast_pow]
  have hexp_a : 1 - p_ast * (1 - α) = 1 / 2 := by rw [hp_ast]; dsimp only [α]; norm_num
  have hexp_b : p_ast * β = 1 / 6 := by rw [hp_ast]; dsimp only [β]; norm_num
  have hsum_le : (m : ℝ) ^ (1 - p_ast * (1 - α)) * ((m ^ 2 : ℕ) : ℝ) ^ (p_ast * β) +
      (m : ℝ) + ((m ^ 2 : ℕ) : ℝ) ^ p_ast ≤ 3 * (m : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hexp_a, hexp_b, hp_ast, hmn2, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_add hm_pos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h_m12 : (m : ℝ) ^ (1 / 2 + 2 * (1 / 6 : ℝ)) ≤ (m : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have h_m1 : (m : ℝ) ≤ (m : ℝ) ^ (4 / 3 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have h_m43 : (m : ℝ) ^ (2 * (2 / 3 : ℝ)) = (m : ℝ) ^ (4 / 3 : ℝ) := by norm_num
    linarith
  have hlog_eq : log2 ((m ^ 2 : ℕ) : ℝ) = 2 * log2 (m : ℝ) := by
    rw [hmn2, log2_def, Real.logb, Real.log_rpow hm_pos]; simp [log2_def, Real.logb]; ring
  have hlog_nn : 0 ≤ log2 (m : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hcomb : (m : ℝ) ^ (5 / 3 : ℝ) ≤ 6 * C_F * (m : ℝ) ^ (4 / 3 : ℝ) * log2 (m : ℝ) := by
    calc (m : ℝ) ^ (5 / 3 : ℝ) ≤ bipartiteZarankiewiczLeft m (m ^ 2) F p_ast := hlow
      _ ≤ C_F * ((m : ℝ) ^ (1 - p_ast * (1 - α)) * ((m ^ 2 : ℕ) : ℝ) ^ (p_ast * β) +
            (m : ℝ) + ((m ^ 2 : ℕ) : ℝ) ^ p_ast) * log2 ((m ^ 2 : ℕ) : ℝ) := hup
      _ ≤ C_F * (3 * (m : ℝ) ^ (4 / 3 : ℝ)) * (2 * log2 (m : ℝ)) := by
          rw [hlog_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hCF.le) le_rfl (by positivity)
            (by positivity)
      _ = 6 * C_F * (m : ℝ) ^ (4 / 3 : ℝ) * log2 (m : ℝ) := by ring
  have hm43_pos : 0 < (m : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hm13 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 6 * C_F * log2 (m : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hcomb hm43_pos.le
    have h53 : (m : ℝ) ^ (5 / 3 : ℝ) / (m : ℝ) ^ (4 / 3 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_sub hm_pos]; norm_num
    have hrhs : 6 * C_F * (m : ℝ) ^ (4 / 3 : ℝ) * log2 (m : ℝ) / (m : ℝ) ^ (4 / 3 : ℝ) =
        6 * C_F * log2 (m : ℝ) := by
      field_simp [hm43_pos.ne']
    linarith
  have hRm := hR (m : ℝ) hmR
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))),
    Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at hRm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm13_pos : 0 < (m : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hlt1 : 6 * C_F / (12 * C_F + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog_lt : 6 * C_F * log2 (m : ℝ) < (m : ℝ) ^ (1 / 3 : ℝ) := by
    calc 6 * C_F * log2 (m : ℝ) = (6 * C_F / Real.log 2) * Real.log (m : ℝ) := by
          rw [log2_def, Real.logb]; ring
      _ ≤ (6 * C_F / Real.log 2) * ((Real.log 2 / (12 * C_F + 1)) * (m : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hRm (by positivity)
      _ = (6 * C_F / (12 * C_F + 1)) * (m : ℝ) ^ (1 / 3 : ℝ) := by
          field_simp [hlog2_pos.ne']
      _ < 1 * (m : ℝ) ^ (1 / 3 : ℝ) := mul_lt_mul_of_pos_right hlt1 hm13_pos
      _ = (m : ℝ) ^ (1 / 3 : ℝ) := one_mul _
  linarith

/-- Counterexample showing the super-threshold bound with `leftActiveCount F - 1` requires
`Fintype.card W₁ ≤ m` when `F` has isolated vertices in `W₁`: for $F \cong K_{1,2} \sqcup K_1$
on $\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2$ (`leftActiveCount F = 1`), $Z(m, n, F) \le m + n$, yet
at $m = 1 < 2 = |W_1|$ and $p = 2 > \max(1, p_*)$, $K_{1, n}$ avoids ordered copies of $F$,
giving $Z_{2, \mathrm{left}}(1, n, F) \ge n^2$ while $(\mathrm{leftActiveCount}(F) - 1) n^2 = 0$. -/
theorem counterexample_zaran_threshold_small_m_isolated :
    let F : SimpleGraph (Fin 2 ⊕ Fin 2) :=
      { Adj := fun x y ↦
          (x = .inl 0 ∧ ∃ v, y = .inr v) ∨ (y = .inl 0 ∧ ∃ v, x = .inr v)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> cases h1.symm.trans h2⟩ }
    F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      F ≠ ⊥ ∧
      leftActiveCount F = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (bipartiteZarankiewicz m n F : ℝ) ≤
          1 * ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) + (m : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (2 : ℝ) ≤ bipartiteZarankiewiczLeft 1 n F 2) ∧
      ¬ (∃ f g : ℕ → ℝ,
        (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ)) ∧
        (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ (2 : ℝ)) ∧
        ∀ m n : ℕ, leftActiveCount F ≤ m → 1 ≤ n →
          bipartiteZarankiewiczLeft m n F 2 ≤
            ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 : ℝ) + f n + g m) := by
  intro F
  have hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, fun {x y} hadj ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
    · rcases x with u | v <;> rcases y with u' | v'
      · rcases hadj with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> cases h2
      · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> cases h1
  have hne : F ≠ ⊥ := by
    intro h; have hadj : F.Adj (.inl 0) (.inr 0) := Or.inl ⟨rfl, 0, rfl⟩
    rw [h] at hadj; exact hadj
  have hleft : leftActiveCount F = 1 := by
    classical
    rw [leftActiveCount_def]
    have hfilt : (univ.filter fun w₁ : Fin 2 ↦ 0 < F.degree (.inl w₁)) = {0} := by
      ext w₁
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rcases fin2_cases w₁ with rfl | rfl
      · constructor
        · intro _; rfl
        · intro _
          rw [← F.card_neighborFinset_eq_degree, card_pos]
          exact ⟨.inr 0, (F.mem_neighborFinset _ _).mpr (Or.inl ⟨rfl, 0, rfl⟩)⟩
      · constructor
        · intro h
          rw [← F.card_neighborFinset_eq_degree, card_pos] at h
          rcases h with ⟨y, hy⟩
          have hy' := (F.mem_neighborFinset _ _).mp hy
          rcases hy' with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact absurd (Sum.inl.inj h1) (by decide)
          · cases h2
        · intro h; cases h
    rw [hfilt, card_singleton]
  have hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        1 * ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) + (m : ℝ)) := by
    intro m n hm hn
    have hnat : bipartiteZarankiewicz m n F ≤ m + n := by
      refine bipartiteZarankiewicz_le_of_forall fun G _ hbipG hfree ↦ ?_
      by_cases hm2 : 2 ≤ m
      · have hdeg : ∀ u : Fin m, G.degree (.inl u) ≤ 1 := fun u ↦ by
          by_contra! hgt
          rw [degree_inl_eq_card_filter_inr hbipG] at hgt
          obtain ⟨v₀, hv₀, v₁, hv₁, hvne⟩ := Finset.one_lt_card.mp hgt
          have hv₀' := (mem_filter.mp hv₀).2
          have hv₁' := (mem_filter.mp hv₁).2
          let u' : Fin m := ⟨(u.val + 1) % m, Nat.mod_lt _ hm⟩
          have hu_ne : u' ≠ u := fun h ↦ by
            have hval : (u.val + 1) % m = u.val := congrArg Fin.val h
            by_cases h1 : u.val + 1 < m
            · rw [Nat.mod_eq_of_lt h1] at hval; omega
            · have heq : u.val + 1 = m := by omega
              rw [heq, Nat.mod_self] at hval
              omega
          let f₁ : Fin 2 ↪ Fin m :=
            ⟨fun i ↦ match i.val with | 0 => u | _ => u', fun x y hxy ↦ by
              rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
              · rfl
              · exact absurd hxy hu_ne.symm
              · exact absurd hxy hu_ne
              · rfl⟩
          let f₂ : Fin 2 ↪ Fin n :=
            ⟨fun j ↦ match j.val with | 0 => v₀ | _ => v₁, fun x y hxy ↦ by
              rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
              · rfl
              · exact absurd hxy hvne
              · exact absurd hxy.symm hvne
              · rfl⟩
          refine hfree (hasBipartiteOrderedCopy_iff.mpr ⟨f₁, f₂, fun x y hadj ↦ ?_⟩)
          rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
          · rcases hadj with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> cases h2
          · rcases fin2_cases x₁ with rfl | rfl
            · rcases fin2_cases y₂ with rfl | rfl
              · exact hv₀'
              · exact hv₁'
            · rcases hadj with ⟨h1, _⟩ | ⟨_, _, h2⟩
              · exact absurd (Sum.inl.inj h1) (by decide)
              · cases h2
          · rcases fin2_cases y₁ with rfl | rfl
            · rcases fin2_cases x₂ with rfl | rfl
              · exact hv₀'.symm
              · exact hv₁'.symm
            · rcases hadj with ⟨_, _, h2⟩ | ⟨h1, _⟩
              · cases h2
              · exact absurd (Sum.inl.inj h1) (by decide)
          · rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).1]
        have hsum : ∑ u : Fin m, G.degree (.inl u) ≤ m := by
          calc ∑ u : Fin m, G.degree (.inl u) ≤ ∑ _ : Fin m, 1 :=
                sum_le_sum fun u _ ↦ hdeg u
            _ = m := by simp
        exact hsum.trans (Nat.le_add_right m n)
      · rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).1]
        have hm1 : m = 1 := by omega
        have hsum : ∑ u : Fin m, G.degree (.inl u) ≤ n := by
          calc ∑ u : Fin m, G.degree (.inl u) ≤ ∑ _ : Fin m, n :=
                sum_le_sum fun u _ ↦ (degree_inl_le_card hbipG u).trans_eq (Fintype.card_fin n)
            _ = m * n := by simp
            _ = n := by rw [hm1, one_mul]
        exact hsum.trans (Nat.le_add_left n m)
    have hr : (bipartiteZarankiewicz m n F : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hnat
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) (1 / 4 : ℝ),
      Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 4 : ℝ)]
  have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (2 : ℝ) ≤ bipartiteZarankiewiczLeft 1 n F 2 := by
    intro n hn
    let G := completeBipartiteGraph (Fin 1) (Fin n)
    have hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
      SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 1) (Fin n)
    have hfree : ¬ HasBipartiteOrderedCopy F G := by
      intro hord
      rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, _, _⟩
      have hcard := Fintype.card_le_of_injective f₁ f₁.injective
      simp at hcard
    have hnorm : bipartiteLeftNorm G 2 = (n : ℝ) ^ (2 : ℝ) := by
      classical
      rw [bipartiteLeftNorm_def]
      have hdeg0 : G.degree (.inl 0) = n := by
        rw [degree_inl_eq_card_filter_inr hbipG 0]
        simp [G]
      simp [hdeg0]
    exact hnorm ▸ bipartiteLeftNorm_le_bipartiteZarankiewiczLeft hbipG hfree 2
  refine ⟨hbipF, hne, hleft, hZ, hge, ?_⟩
  rintro ⟨f, g, hf, _, hbound⟩
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (hf.bound (by norm_num : (0 : ℝ) < 1 / 4))
  let N := max 2 (max Nf ⌈|g 1| + 1⌉₊)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfN := hNf N ((le_max_left _ _).trans (le_max_right _ _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le 2)] at hfN
  have hf_le : f N ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (2 : ℝ) := (le_abs_self (f N)).trans hfN
  have hg_le : g 1 < (N : ℝ) := by
    have h1 : |g 1| + 1 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    linarith [le_abs_self (g 1)]
  have hN_sq : 2 * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2]
  have hup := hbound 1 N (by rw [hleft]) hN1
  rw [hleft, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add] at hup
  have hlow := hge N hN1
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ (2 : ℝ) := by positivity
  nlinarith

end ZarankiewiczCounterexamples

end Papers.arxiv_2411_15579
