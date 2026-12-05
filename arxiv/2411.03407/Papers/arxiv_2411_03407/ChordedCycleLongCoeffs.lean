module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v1),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.ChordedCycleShortCoeffs

/-!
# Sufficiency: Vanishing of Long-Chord Coefficients

Second part of the sufficiency proof of Theorem `thm:main-theorem`: given a valid inequality
$b^\top x \le \beta$ satisfied at equality by all partition vectors $x^P$ attaining equality in
the $q$-chorded $k$-cycle inequality (with $2 \le q$, $2q \le k$, $k \equiv 1 \pmod q$, and
Condition `(ii)`: if $k = 3q + 1$, then $q = 3$ or $q$ is even), we prove that every long chord
coefficient $b_{\{i, i+p\}}$ vanishes for $q + 1 \le p \le \lfloor k / 2 \rfloor$:

1. `b_long_chord_m3_q3_eq_zero`: case $k = 10, q = 3$ ($p \in \{4, 5\}$).
2. `b_long_chord_m3_even_eq_zero`: case $k = 3q + 1$ with $q \ge 4$ even, proved by strong
   induction on $p \in [q + 1, k / 2]$ via `\eqref{eq:construction-n3}` and odd-$k$ negation
   iteration.
3. `b_sq_add_q_and_one_eq_zero` and `b_long_chord_m_ge_four_eq_zero`: case $k = m q + 1$ with
   $m \ge 4$, proving $b_{\{i, i + s q + q\}} = b_{\{i, i + s q + 1\}} = 0$ for all
   $1 \le s \le m - 3$ and combining with `b_sq_add_j_eq_zero`.
4. `b_long_chord_eq_zero`: unified vanishing of all long chords $q + 1 \le p \le k / 2$.
5. `long_chord_sq_add_q_tuple_not_kq_feasible_q2` and `long_chord_sq_add_q_formula_counterexample`:
   formalized witnesses for the proof-level display in `chorded-cycles.tex` lines 331–335.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v1`, Section 4,
  lines 252–347): vanishing of $b_{\{i, i+p\}}$ for $p \in \{q + 1, \dots, \lfloor k / 2 \rfloor\}$.

## Formalization notes

- In `sections/chorded-cycles.tex` (`arXiv:2411.03407v1`, Section 4,
  lines 331–335), the unnumbered 4-term $\psi$-display for $b_{\{i, i + s q + q\}}$ uses block size
  $3 > q$ in its fourth tuple when $q = 2$ (`long_chord_sq_add_q_tuple_not_kq_feasible_q2`) and,
  for $q \ge 3$ ($k = 17, q = 4, s = 1$), evaluates on the basis functional $e_{\{14, 8\}}$ to
  $1 \ne 0 = b_{\{0, 8\}}$ (`long_chord_sq_add_q_formula_counterexample`). Theorem
  `thm:main-theorem` itself holds as stated and is proved for all $m \ge 4$ and $q \ge 2$ via
  `b_sq_add_q_and_one_eq_zero`. See `README.md#formalization-notes`.
-/

public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Case $m = 3, q = 3$ ($k = 10$) -/

section CaseM3Q3

/-- Vanishing of long chords $p \in \{4, 5\}$ when $k = 10$ and $q = 3$. -/
theorem b_long_chord_m3_q3_eq_zero {b : CompleteEdge 10 → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin 10)),
      qChordedCycleVec 10 3 (by omega) (by omega) ⬝ᵥ partitionVec P = qChordedCycleRHS 10 3 →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod 10) {p : ℕ} (hp4 : 4 ≤ p) (hp5 : p ≤ 5)
    (hp0 : (p : ZMod 10) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    b (chordEdge (by omega : 2 ≤ 10) i (p : ZMod 10) hp0) = 0 := by
  let hk : 2 ≤ 10 := by omega
  have hceil : Nat.ceil (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 4 :=
    ceil_div_mul_add_one (m := 3) (by omega) (by omega) rfl
  let f : ZMod 10 → ℝ := fun x ↦ b (zmodEdge hk x (x + 4))
  let g : ZMod 10 → ℝ := fun x ↦ b (zmodEdge hk x (x + 5))
  have hf_symm : ∀ x : ZMod 10, b (zmodEdge hk x (x + 6)) = f (x + 6) := fun x ↦ by
    dsimp only [f]
    have h64 : x + 6 + 4 = x := by
      calc x + 6 + 4 = x + (6 + 4) := add_assoc x 6 4
        _ = x + 0 := by rw [show (6 : ZMod 10) + 4 = 0 by decide]
        _ = x := add_zero x
    rw [h64, zmodEdge_symm]
  have hg_symm : ∀ x : ZMod 10, g (x + 5) = g x := fun x ↦ by
    dsimp only [g]
    have h55 : x + 5 + 5 = x := by
      calc x + 5 + 5 = x + (5 + 5) := add_assoc x 5 5
        _ = x + 0 := by rw [show (5 : ZMod 10) + 5 = 0 by decide]
        _ = x := add_zero x
    rw [h55, zmodEdge_symm]
  have hA : ∀ x : ZMod 10, f x + g x + f (x + 6) = 0 := fun x ↦ by
    have hpsi := psi_sum_range_eq_zero (k := 10) (q := 3) (by omega) (by omega) hb_eq x
      (sizes := [1, 3, 3, 3]) (by decide)
      (fun s hs ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega)
      (fun s hs ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega)
      (by rw [hceil]; decide) (r₁ := 0) (r₂ := 2) (by omega) (by decide)
      (by change 3 ≤ 4 - (0 + 1); omega) (by change 3 ≤ 10 - (4 + 3) + 0; omega)
    change ∑ α ∈ Finset.range 1, ∑ γ ∈ Finset.range 3,
      b (zmodEdge hk (x + ((0 + α : ℕ) : ZMod 10)) (x + ((4 + γ : ℕ) : ZMod 10))) = 0 at hpsi
    rw [Finset.sum_range_one, show Finset.range 3 = {0, 1, 2} by decide] at hpsi
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton, add_zero, Nat.cast_zero] at hpsi
    have e0 : zmodEdge hk x (x + ((4 : ℕ) : ZMod 10)) = zmodEdge hk x (x + 4) := by norm_num
    have e1 : zmodEdge hk x (x + ((4 + 1 : ℕ) : ZMod 10)) = zmodEdge hk x (x + 5) := by norm_num
    have e2 : zmodEdge hk x (x + ((4 + 2 : ℕ) : ZMod 10)) = zmodEdge hk x (x + 6) := by norm_num
    rw [e0, e1, e2, hf_symm] at hpsi
    dsimp only [f, g]
    linarith
  have hC : ∀ x : ZMod 10, g x + f (x + 6) + f (x + 1) + g (x + 1) = 0 := fun x ↦ by
    have hpsi := psi_sum_range_eq_zero (k := 10) (q := 3) (by omega) (by omega) hb_eq x
      (sizes := [2, 3, 2, 3]) (by decide)
      (fun s hs ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega)
      (fun s hs ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega)
      (by rw [hceil]; decide) (r₁ := 0) (r₂ := 2) (by omega) (by decide)
      (by change 3 ≤ 5 - (0 + 2); omega) (by change 3 ≤ 10 - (5 + 2) + 0; omega)
    change ∑ α ∈ Finset.range 2, ∑ γ ∈ Finset.range 2,
      b (zmodEdge hk (x + ((0 + α : ℕ) : ZMod 10)) (x + ((5 + γ : ℕ) : ZMod 10))) = 0 at hpsi
    rw [show Finset.range 2 = {0, 1} by decide] at hpsi
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton, zero_add, add_zero, Nat.cast_zero, Nat.cast_one] at hpsi
    have e00 : zmodEdge hk x (x + ((5 : ℕ) : ZMod 10)) = zmodEdge hk x (x + 5) := by norm_num
    have e01 : zmodEdge hk x (x + ((5 + 1 : ℕ) : ZMod 10)) = zmodEdge hk x (x + 6) := by norm_num
    have e10 : zmodEdge hk (x + 1) (x + ((5 : ℕ) : ZMod 10)) =
        zmodEdge hk (x + 1) ((x + 1) + 4) :=
      congrArg (zmodEdge hk (x + 1))
        (by rw [add_assoc, show (1 : ZMod 10) + 4 = ((5 : ℕ) : ZMod 10) by decide])
    have e11 : zmodEdge hk (x + 1) (x + ((5 + 1 : ℕ) : ZMod 10)) =
        zmodEdge hk (x + 1) ((x + 1) + 5) :=
      congrArg (zmodEdge hk (x + 1))
        (by rw [add_assoc, show (1 : ZMod 10) + 5 = ((5 + 1 : ℕ) : ZMod 10) by decide])
    rw [e00, e01, e10, e11, hf_symm] at hpsi
    dsimp only [f, g]
    linarith
  have hf_step : ∀ x : ZMod 10, f (x + 7) = -f x := fun x ↦ by
    have h1 := hA x
    have h2 := hA (x + 1)
    have h3 := hC x
    have hx7 : x + 1 + 6 = x + 7 := by ring
    rw [hx7] at h2
    linarith
  have h77 : ∀ y : ZMod 10, ∀ a c : ZMod 10, a + 7 = c → y + a + 7 = y + c := fun y a c hac ↦ by
    rw [add_assoc, hac]
  have hf6 : ∀ x : ZMod 10, f (x + 6) = f x := fun x ↦ by
    have s1 := hf_step x
    have s2 := hf_step (x + 7)
    have s3 := hf_step (x + 4)
    have s4 := hf_step (x + 1)
    have s5 := hf_step (x + 8)
    have s6 := hf_step (x + 5)
    have s7 := hf_step (x + 2)
    have s8 := hf_step (x + 9)
    rw [h77 x 7 4 (by decide)] at s2
    rw [h77 x 4 1 (by decide)] at s3
    rw [h77 x 1 8 (by decide)] at s4
    rw [h77 x 8 5 (by decide)] at s5
    rw [h77 x 5 2 (by decide)] at s6
    rw [h77 x 2 9 (by decide)] at s7
    rw [h77 x 9 6 (by decide)] at s8
    linarith
  have hf5 : ∀ x : ZMod 10, f (x + 5) = -f x := fun x ↦ by
    have s1 := hf_step x
    have s2 := hf_step (x + 7)
    have s3 := hf_step (x + 4)
    have s4 := hf_step (x + 1)
    have s5 := hf_step (x + 8)
    rw [h77 x 7 4 (by decide)] at s2
    rw [h77 x 4 1 (by decide)] at s3
    rw [h77 x 1 8 (by decide)] at s4
    rw [h77 x 8 5 (by decide)] at s5
    linarith
  have hg_eq : ∀ x : ZMod 10, g x = -2 * f x := fun x ↦ by
    have h1 := hA x
    have h2 := hf6 x
    linarith
  have hf0 : ∀ x : ZMod 10, f x = 0 := fun x ↦ by
    have h1 := hg_symm x
    rw [hg_eq (x + 5), hg_eq x, hf5 x] at h1
    linarith
  have hg0 : ∀ x : ZMod 10, g x = 0 := fun x ↦ by rw [hg_eq x, hf0 x, mul_zero]
  have hp_cases : p = 4 ∨ p = 5 := by omega
  rcases hp_cases with rfl | rfl
  · rw [← zmodEdge_add hk i ((4 : ℕ) : ZMod 10) hp0]
    simpa [f] using hf0 i
  · rw [← zmodEdge_add hk i ((5 : ℕ) : ZMod 10) hp0]
    simpa [g] using hg0 i

end CaseM3Q3

/-! ### 2. Case $m = 3, q \ge 2$ even ($k = 3q + 1$) -/

section CaseM3Even

private lemma psi_four_blocks_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hk_eq : k = 3 * q + 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by omega : 2 * q ≤ k) ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i₀ : ZMod k) {h d : ℕ} (hh1 : 1 ≤ h) (hhq : h ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (hhd : h + d = q + 1) :
    ∑ α ∈ Finset.range h, ∑ γ ∈ Finset.range d,
      b (zmodEdge (by omega : 2 ≤ k) (i₀ + (α : ZMod k))
        (i₀ + ((h + q + γ : ℕ) : ZMod k))) = 0 := by
  let sizes : List ℕ := [h, q, d, q]
  have hsum : sizes.sum = k := by simp only [sizes, List.sum_cons, List.sum_nil]; omega
  have hpos : ∀ s ∈ sizes, 1 ≤ s := fun s hs ↦ by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hle : ∀ s ∈ sizes, s ≤ q := fun s hs ↦ by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  have hlen4 : sizes.length = 4 := rfl
  have hlen : sizes.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [ceil_div_mul_add_one (m := 3) hq2 (by omega) hk_eq]; rfl
  have hs0 : sizes[0]'(by omega) = h := rfl
  have hs2 : sizes[2]'(by omega) = d := rfl
  have hb0 : blockStart sizes 0 = 0 := rfl
  have hb2 : blockStart sizes 2 = h + q := by
    dsimp only [sizes]
    rw [blockStart_cons_succ h [q, d, q] (by simp),
      blockStart_cons_succ q [d, q] (by simp), blockStart_zero]
    omega
  have hpsi := psi_sum_range_eq_zero hq2 (by omega : 2 * q ≤ k) hb_eq i₀ hsum hpos hle hlen
    (r₁ := 0) (r₂ := 2) (by omega) (by omega)
    (by rw [hb0, hs0, hb2]; omega)
    (by rw [hb0, hs2, hb2]; omega)
  simpa only [hs0, hs2, hb0, hb2, zero_add] using hpsi

/-- Vanishing of long chords $q + 1 \le p \le k / 2$ when $k = 3q + 1$ and $q \ge 2$ is even,
following `\eqref{eq:construction-n3}`. -/
theorem b_long_chord_m3_even_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q)
    (hk_eq : k = 3 * q + 1) {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by omega) ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) {p : ℕ} (hp_lo : q + 1 ≤ p) (hp_hi : 2 * p ≤ k)
    (hp0 : (p : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    b (chordEdge (by omega : 2 ≤ k) i (p : ZMod k) hp0) = 0 := by
  let hk : 2 ≤ k := by omega
  have hmain : ∀ d : ℕ, 1 ≤ d → 2 * (q + d) ≤ k →
      ∀ j : ZMod k, b (zmodEdge hk j (j + ((q + d : ℕ) : ZMod k))) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd1 hdk
      have hd_lt_q : d < q := by omega
      have hstep : ∀ j : ZMod k,
          b (zmodEdge hk j (j + ((q + d : ℕ) : ZMod k))) =
            -b (zmodEdge hk (j - (q : ZMod k))
              (j - (q : ZMod k) + ((q + d : ℕ) : ZMod k))) := by
        intro j
        have hP1 := psi_four_blocks_eq_zero (by omega : 2 ≤ q) hk_eq hb_eq
          (j + (d : ZMod k)) (h := 1) (d := q) le_rfl (by omega) (by omega) le_rfl (by omega)
        have hP2 := psi_four_blocks_eq_zero (by omega : 2 ≤ q) hk_eq hb_eq
          j (h := d) (d := q + 1 - d) hd1 (by omega) (by omega) (by omega) (by omega)
        have hP3 := psi_four_blocks_eq_zero (by omega : 2 ≤ q) hk_eq hb_eq
          j (h := d + 1) (d := q - d) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [Finset.sum_range_one, Nat.cast_zero, add_zero] at hP1
        have hqd_eq : q = (q - d) + d := by omega
        conv_lhs at hP1 => arg 1; rw [hqd_eq]
        rw [Finset.sum_range_add] at hP1
        have hP2_split :
            (∑ α ∈ Finset.range d, ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + γ : ℕ) : ZMod k)))) +
            (∑ α ∈ Finset.range d,
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + (q - d) : ℕ) : ZMod k)))) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ ?_) hP2
          have hq1d : (q - d) + 1 = q + 1 - d := by omega
          rw [← Finset.sum_range_succ _ (q - d), hq1d]
        have hP3_split :
            (∑ α ∈ Finset.range d, ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k)))) +
            (∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (d : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k)))) = 0 := by
          rw [← Finset.sum_range_succ (fun α ↦ ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k)))) d]
          exact hP3
        have hP1_first :
            (∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (d : ZMod k)) (j + (d : ZMod k) + ((1 + q + γ : ℕ) : ZMod k)))) =
            ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (d : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k))) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          congr 2; push_cast; ring
        have hdiff_mid :
            (∑ α ∈ Finset.range d, ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + γ : ℕ) : ZMod k)))) -
            (∑ α ∈ Finset.range d, ∑ γ ∈ Finset.range (q - d),
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k)))) =
            ∑ α ∈ Finset.range d,
              (b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q : ℕ) : ZMod k))) -
               b (zmodEdge hk (j + (α : ZMod k)) (j + ((2 * q : ℕ) : ZMod k)))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have h1 := Finset.sum_range_succ'
            (fun γ ↦ b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + γ : ℕ) : ZMod k))))
            (q - d - 1)
          have h2 := Finset.sum_range_succ
            (fun γ ↦ b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + 1 + q + γ : ℕ) : ZMod k))))
            (q - d - 1)
          have hqd1 : q - d - 1 + 1 = q - d := by omega
          rw [hqd1] at h1 h2
          have hmid_eq :
              (∑ t ∈ Finset.range (q - d - 1),
                b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + (t + 1) : ℕ) : ZMod k)))) =
              ∑ t ∈ Finset.range (q - d - 1),
                b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + 1 + q + t : ℕ) : ZMod k))) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have heq : d + q + (t + 1) = d + 1 + q + t := by omega
            rw [heq]
          have h2q_eq : d + 1 + q + (q - d - 1) = 2 * q := by omega
          rw [h1, h2, hmid_eq, add_zero, h2q_eq]
          ring
        have hcancel_2q :
            (∑ α ∈ Finset.range d,
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q + (q - d) : ℕ) : ZMod k)))) =
            ∑ α ∈ Finset.range d,
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((2 * q : ℕ) : ZMod k))) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have heq : d + q + (q - d) = 2 * q := by omega
          rw [heq]
        have hsum_eq_zero :
            (∑ α ∈ Finset.range d,
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q : ℕ) : ZMod k)))) +
            (∑ x ∈ Finset.range d,
              b (zmodEdge hk (j + (d : ZMod k))
                (j + (d : ZMod k) + ((1 + q + (q - d + x) : ℕ) : ZMod k)))) = 0 := by
          rw [hP1_first] at hP1
          rw [Finset.sum_sub_distrib] at hdiff_mid
          linarith [hP1, hP2_split, hP3_split, hdiff_mid, hcancel_2q]
        have hk_zero : ((3 * q + 1 : ℕ) : ZMod k) = 0 := by
          rw [← hk_eq, ZMod.natCast_self]
        have hleft_ih :
            (∑ α ∈ Finset.range d,
              b (zmodEdge hk (j + (α : ZMod k)) (j + ((d + q : ℕ) : ZMod k)))) =
            b (zmodEdge hk j (j + ((q + d : ℕ) : ZMod k))) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => arg 1; rw [hd_eq]
          rw [Finset.sum_range_succ']
          have h0 : zmodEdge hk (j + ((0 : ℕ) : ZMod k)) (j + ((d + q : ℕ) : ZMod k)) =
              zmodEdge hk j (j + ((q + d : ℕ) : ZMod k)) := by
            rw [Nat.cast_zero, add_zero, add_comm d q]
          have hih_sum :
              (∑ x ∈ Finset.range (d - 1),
                b (zmodEdge hk (j + ((x + 1 : ℕ) : ZMod k)) (j + ((d + q : ℕ) : ZMod k)))) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [Finset.mem_range] at hx
            have hlt : d - 1 - x < d := by omega
            have hge1 : 1 ≤ d - 1 - x := by omega
            have hle_k : 2 * (q + (d - 1 - x)) ≤ k := by omega
            have heq : j + ((d + q : ℕ) : ZMod k) =
                (j + ((x + 1 : ℕ) : ZMod k)) + ((q + (d - 1 - x) : ℕ) : ZMod k) := by
              have hnat : d + q = (x + 1) + (q + (d - 1 - x)) := by omega
              rw [hnat, Nat.cast_add, add_assoc]
            rw [heq]
            exact ih (d - 1 - x) hlt hge1 hle_k (j + ((x + 1 : ℕ) : ZMod k))
          rw [hih_sum, zero_add, h0]
        have hright_ih :
            (∑ x ∈ Finset.range d,
              b (zmodEdge hk (j + (d : ZMod k))
                (j + (d : ZMod k) + ((1 + q + (q - d + x) : ℕ) : ZMod k)))) =
            b (zmodEdge hk (j - (q : ZMod k))
              (j - (q : ZMod k) + ((q + d : ℕ) : ZMod k))) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => arg 1; rw [hd_eq]
          rw [Finset.sum_range_succ']
          have h0 :
              b (zmodEdge hk (j + (d : ZMod k))
                (j + (d : ZMod k) + ((1 + q + (q - d + 0) : ℕ) : ZMod k))) =
              b (zmodEdge hk (j - (q : ZMod k))
                (j - (q : ZMod k) + ((q + d : ℕ) : ZMod k))) := by
            rw [zmodEdge_symm hk (j + (d : ZMod k))]
            have heq1 : j + (d : ZMod k) + ((1 + q + (q - d + 0) : ℕ) : ZMod k) =
                j - (q : ZMod k) := by
              have hnat : d + (1 + q + (q - d + 0)) + q = 3 * q + 1 := by omega
              have hcast : ((d + (1 + q + (q - d + 0)) + q : ℕ) : ZMod k) = 0 := by
                rw [hnat, hk_zero]
              push_cast at hcast ⊢
              linear_combination hcast
            have heq2 : j + (d : ZMod k) = j - (q : ZMod k) + ((q + d : ℕ) : ZMod k) := by
              push_cast; ring
            rw [heq1, heq2]
          have hih_sum :
              (∑ x ∈ Finset.range (d - 1),
                b (zmodEdge hk (j + (d : ZMod k))
                  (j + (d : ZMod k) + ((1 + q + (q - d + (x + 1)) : ℕ) : ZMod k)))) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [Finset.mem_range] at hx
            rw [zmodEdge_symm hk (j + (d : ZMod k))]
            let x₀ := j + (d : ZMod k) + ((1 + q + (q - d + (x + 1)) : ℕ) : ZMod k)
            have hlt : d - 1 - x < d := by omega
            have hge1 : 1 ≤ d - 1 - x := by omega
            have hle_k : 2 * (q + (d - 1 - x)) ≤ k := by omega
            have heq : j + (d : ZMod k) = x₀ + ((q + (d - 1 - x) : ℕ) : ZMod k) := by
              dsimp only [x₀]
              have hnat : (1 + q + (q - d + (x + 1))) + (q + (d - 1 - x)) = 3 * q + 1 := by
                omega
              have hcast :
                  (((1 + q + (q - d + (x + 1))) + (q + (d - 1 - x)) : ℕ) : ZMod k) = 0 := by
                rw [hnat, hk_zero]
              push_cast at hcast ⊢
              linear_combination -hcast
            change b (zmodEdge hk x₀ (j + (d : ZMod k))) = 0
            rw [heq]
            exact ih (d - 1 - x) hlt hge1 hle_k x₀
          rw [hih_sum, zero_add, h0]
        rw [hleft_ih, hright_ih] at hsum_eq_zero
        linarith
      intro j
      have hiter : ∀ n : ℕ,
          b (zmodEdge hk j (j + ((q + d : ℕ) : ZMod k))) =
            (-1 : ℝ) ^ n * b (zmodEdge hk (j - (n : ZMod k) * (q : ZMod k))
              (j - (n : ZMod k) * (q : ZMod k) + ((q + d : ℕ) : ZMod k))) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [ihn, hstep (j - (n : ZMod k) * (q : ZMod k))]
          have hsub_eq : j - (n : ZMod k) * (q : ZMod k) - (q : ZMod k) =
              j - ((n + 1 : ℕ) : ZMod k) * (q : ZMod k) := by push_cast; ring
          rw [hsub_eq, pow_succ]
          ring
      have hk_iter := hiter k
      obtain ⟨r, hr⟩ := hq_even
      have hk_odd : Odd k := ⟨3 * r, by omega⟩
      rw [hk_odd.neg_one_pow, ZMod.natCast_self, zero_mul, sub_zero] at hk_iter
      linarith
  have hp_eq : p = q + (p - q) := by omega
  have h0 := hmain (p - q) (by omega) (by omega) i
  rw [← hp_eq, zmodEdge_add hk i (p : ZMod k) hp0] at h0
  exact h0

end CaseM3Even

/-! ### 3. Case $m \ge 4$ ($k = m q + 1$) and unified long-chord vanishing -/

section CaseMGeFour

private lemma psi_mid_back_eq_zero {k q m : ℕ} (hq2 : 2 ≤ q) (hm4 : 4 ≤ m) (hk_eq : k = m * q + 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by nlinarith : 2 * q ≤ k) ⬝ᵥ partitionVec P =
        qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i₀ : ZMod k) {h s c : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m - 3)
    (hh1 : 1 ≤ h) (hhq : h ≤ q) (hc1 : 1 ≤ c) (hcq : c ≤ q) (hhc : h + c = q + 1) :
    ∑ α ∈ Finset.range h, ∑ γ ∈ Finset.range c,
      b (zmodEdge (by nlinarith : 2 ≤ k) (i₀ + (α : ZMod k))
        (i₀ + ((h + s * q + γ : ℕ) : ZMod k))) = 0 := by
  let hk : 2 ≤ k := by nlinarith
  have hqk : 2 * q ≤ k := by nlinarith
  let mid := List.replicate s q
  let back := List.replicate (m - s - 1) q
  let T := h :: (mid ++ c :: back)
  have hmid_len : mid.length = s := List.length_replicate
  have hback_len : back.length = m - s - 1 := List.length_replicate
  have hm_eq : s + (m - s - 1) + 1 = m := by omega
  have hsum : T.sum = k := by
    simp only [T, mid, back, List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    have hmul : s * q + (m - s - 1) * q + q = m * q := by
      calc s * q + (m - s - 1) * q + q = (s + (m - s - 1) + 1) * q := by ring
        _ = m * q := by rw [hm_eq]
    omega
  have hpos : ∀ x ∈ T, 1 ≤ x := fun x hx ↦ by
    simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> omega
  have hle : ∀ x ∈ T, x ≤ q := fun x hx ↦ by
    simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> omega
  have hlen : T.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [ceil_div_mul_add_one hq2 (by omega) hk_eq]
    simp only [T, List.length_cons, List.length_append, hmid_len, hback_len]
    omega
  have hs1_lt : s + 1 < T.length := by
    simp only [T, List.length_cons, List.length_append, hmid_len, hback_len]; omega
  have hT0 : T[0] = h := rfl
  have hTs1 : T[s + 1] = c := by
    dsimp only [T]
    rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
    simp [hmid_len]
  have hb0 : blockStart T 0 = 0 := blockStart_zero T
  have hbs1 : blockStart T (s + 1) = h + s * q := by
    dsimp only [T]
    rw [blockStart_cons_succ h _ (by simp [hmid_len]), blockStart_replicate_append]
  have hgap_fwd : q ≤ blockStart T (s + 1) - (blockStart T 0 + T[0]) := by
    rw [hb0, hT0, hbs1]
    have : 1 * q ≤ s * q := Nat.mul_le_mul_right q hs1
    omega
  have hgap_bwd : q ≤ k - (blockStart T (s + 1) + T[s + 1]) + blockStart T 0 := by
    rw [hb0, hTs1, hbs1]
    have hms : 2 ≤ m - s - 1 := by omega
    have : 2 * q ≤ (m - s - 1) * q := Nat.mul_le_mul_right q hms
    have hmul : s * q + (m - s - 1) * q + q = m * q := by
      have hm' : s + (m - s - 1) + 1 = m := by omega
      calc s * q + (m - s - 1) * q + q = (s + (m - s - 1) + 1) * q := by ring
        _ = m * q := by rw [hm']
    omega
  have hpsi := psi_sum_range_eq_zero hq2 hqk hb_eq i₀ hsum hpos hle hlen (by omega : 0 < s + 1)
    hs1_lt hgap_fwd hgap_bwd
  simpa only [hT0, hTs1, hb0, hbs1, zero_add] using hpsi

/-- For $k = m q + 1$ with $m \ge 4$ and $q \ge 2$, the residue-$0$ and residue-$1$ long chord
coefficients $b_{\{i, i + (s + 1) q\}}$ and $b_{\{i, i + s q + 1\}}$ vanish for all
$1 \le s \le m - 3$ and $i \in \mathbb{Z}_k$. -/
theorem b_sq_add_q_and_one_eq_zero {k q m : ℕ} (hq2 : 2 ≤ q) (hm4 : 4 ≤ m) (hk_eq : k = m * q + 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by nlinarith : 2 * q ≤ k) ⬝ᵥ partitionVec P =
        qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β) :
    ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ i : ZMod k,
      b (zmodEdge (by nlinarith : 2 ≤ k) i (i + (((s + 1) * q : ℕ) : ZMod k))) = 0 ∧
      b (zmodEdge (by nlinarith : 2 ≤ k) i (i + ((s * q + 1 : ℕ) : ZMod k))) = 0 := by
  let hk : 2 ≤ k := by nlinarith
  have hqk : 2 * q ≤ k := by nlinarith
  have hceil : Nat.ceil ((k : ℝ) / (q : ℝ)) = m + 1 :=
    ceil_div_mul_add_one hq2 (by omega) hk_eq
  have hmid_zero : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ x : ZMod k, ∀ t ∈ Finset.range (q - 2),
      b (zmodEdge hk x (x + ((s * q + (t + 2) : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm x t ht
    rw [Finset.mem_range] at ht
    have hp0 : ((s * q + (t + 2) : ℕ) : ZMod k) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt (by omega)
        (by have h1 : s + 3 ≤ m := by omega
            have h2 : t + 3 ≤ q := by omega
            nlinarith)
    rw [zmodEdge_add hk x ((s * q + (t + 2) : ℕ) : ZMod k) hp0]
    exact b_sq_add_j_eq_zero hq2 hm4 hk_eq hb_eq x hs1 hsm (by omega) (by omega) hp0
  have hF1 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ i : ZMod k,
      b (zmodEdge hk i (i + ((s * q + 1 : ℕ) : ZMod k))) +
        b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm i
    have hpsi := psi_mid_back_eq_zero hq2 hm4 hk_eq hb_eq i hs1 hsm
      (h := 1) (c := q) (by omega) (by omega) (by omega) le_rfl (by omega)
    rw [Finset.sum_range_one] at hpsi
    simp only [Nat.cast_zero, add_zero] at hpsi
    have hqr : q = (q - 2 + 1) + 1 := by omega
    have hq_split :
        (∑ γ ∈ Finset.range q, b (zmodEdge hk i (i + ((1 + s * q + γ : ℕ) : ZMod k)))) =
        b (zmodEdge hk i (i + ((s * q + 1 : ℕ) : ZMod k))) +
          b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) := by
      conv_lhs => arg 1; rw [hqr]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : 1 + s * q + 0 = s * q + 1 := by omega
      have hlast : 1 + s * q + (q - 2 + 1) = (s + 1) * q := by
        have : q - 2 + 2 = q := by omega
        calc 1 + s * q + (q - 2 + 1) = s * q + (q - 2 + 2) := by omega
          _ = (s + 1) * q := by rw [this]; ring
      have hmid :
          (∑ x ∈ Finset.range (q - 2),
            b (zmodEdge hk i (i + ((1 + s * q + (x + 1) : ℕ) : ZMod k)))) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have heq : 1 + s * q + (t + 1) = s * q + (t + 2) := by omega
        rw [heq]
        exact hmid_zero s hs1 hsm i t ht
      rw [hmid, zero_add, h0, hlast]
    rwa [hq_split] at hpsi
  have hF2 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ i : ZMod k,
      b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) +
        b (zmodEdge hk (i + 1) ((i + 1) + ((s * q + 1 : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm i
    have hpsi := psi_mid_back_eq_zero hq2 hm4 hk_eq hb_eq i hs1 hsm
      (h := 2) (c := q - 1) (by omega) hq2 (by omega) (by omega) (by omega)
    rw [show Finset.range 2 = {0, 1} by decide,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton] at hpsi
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hpsi
    have hqr : q - 1 = (q - 2) + 1 := by omega
    have hrow0 :
        (∑ γ ∈ Finset.range (q - 1), b (zmodEdge hk i (i + ((2 + s * q + γ : ℕ) : ZMod k)))) =
        b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) := by
      conv_lhs => arg 1; rw [hqr]
      rw [Finset.sum_range_succ]
      have hmid :
          (∑ x ∈ Finset.range (q - 2),
            b (zmodEdge hk i (i + ((2 + s * q + x : ℕ) : ZMod k)))) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have heq : 2 + s * q + t = s * q + (t + 2) := by omega
        rw [heq]
        exact hmid_zero s hs1 hsm i t ht
      have hlast : 2 + s * q + (q - 2) = (s + 1) * q := by
        have : q - 2 + 2 = q := by omega
        calc 2 + s * q + (q - 2) = s * q + (q - 2 + 2) := by omega
          _ = (s + 1) * q := by rw [this]; ring
      rw [hmid, zero_add, hlast]
    have hrow1 :
        (∑ γ ∈ Finset.range (q - 1),
          b (zmodEdge hk (i + 1) (i + ((2 + s * q + γ : ℕ) : ZMod k)))) =
        b (zmodEdge hk (i + 1) ((i + 1) + ((s * q + 1 : ℕ) : ZMod k))) := by
      conv_lhs => arg 1; rw [hqr]
      rw [Finset.sum_range_succ']
      have hmid :
          (∑ x ∈ Finset.range (q - 2),
            b (zmodEdge hk (i + 1) (i + ((2 + s * q + (x + 1) : ℕ) : ZMod k)))) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have heq : i + ((2 + s * q + (t + 1) : ℕ) : ZMod k) =
            (i + 1) + ((s * q + (t + 2) : ℕ) : ZMod k) := by
          have hnat : 2 + s * q + (t + 1) = 1 + (s * q + (t + 2)) := by omega
          rw [hnat, Nat.cast_add, Nat.cast_one, ← add_assoc]
        rw [heq]
        exact hmid_zero s hs1 hsm (i + 1) t ht
      have hfirst : i + ((2 + s * q + 0 : ℕ) : ZMod k) =
          (i + 1) + ((s * q + 1 : ℕ) : ZMod k) := by
        have hnat : 2 + s * q + 0 = 1 + (s * q + 1) := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one, ← add_assoc]
      rw [hmid, zero_add, hfirst]
    rwa [hrow0, hrow1] at hpsi
  let c : ℕ → ℝ := fun s ↦ b (zmodEdge hk 0 (((s + 1) * q : ℕ) : ZMod k))
  have hc_const : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ i : ZMod k,
      b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) = c s := by
    intro s hs1 hsm
    have hsucc : ∀ i : ZMod k,
        b (zmodEdge hk (i + 1) ((i + 1) + (((s + 1) * q : ℕ) : ZMod k))) =
          b (zmodEdge hk i (i + (((s + 1) * q : ℕ) : ZMod k))) := fun i ↦ by
      have h1 := hF1 s hs1 hsm (i + 1)
      have h2 := hF2 s hs1 hsm i
      linarith
    have hnat : ∀ n : ℕ,
        b (zmodEdge hk (n : ZMod k) ((n : ZMod k) + (((s + 1) * q : ℕ) : ZMod k))) = c s := by
      intro n
      induction n with
      | zero => simp [c]
      | succ n ih => rw [Nat.cast_add, Nat.cast_one, hsucc (n : ZMod k), ih]
    let _ : NeZero k := ⟨by omega⟩
    intro i
    rw [← ZMod.natCast_zmod_val i]
    exact hnat i.val
  have hc_one : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ i : ZMod k,
      b (zmodEdge hk i (i + ((s * q + 1 : ℕ) : ZMod k))) = -c s := fun s hs1 hsm i ↦ by
    have h1 := hF1 s hs1 hsm i
    rw [hc_const s hs1 hsm i] at h1
    linarith
  have hShift : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 →
      ∑ α ∈ Finset.range q, ∑ γ ∈ Finset.range q,
        b (zmodEdge hk (α : ZMod k) ((((s + 1) * q + γ : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm
    let mid := List.replicate s q
    let back := List.replicate (m - s - 2) q
    let T := q :: (mid ++ q :: (back ++ [1]))
    have hmid_len : mid.length = s := List.length_replicate
    have hback_len : back.length = m - s - 2 := List.length_replicate
    have hm_eq : s + (m - s - 2) + 2 = m := by omega
    have hsum : T.sum = k := by
      simp only [T, mid, back, List.sum_cons, List.sum_append, List.sum_replicate,
        List.sum_nil, add_zero, smul_eq_mul]
      have hmul : s * q + (m - s - 2) * q + 2 * q = m * q := by
        calc s * q + (m - s - 2) * q + 2 * q = (s + (m - s - 2) + 2) * q := by ring
          _ = m * q := by rw [hm_eq]
      omega
    have hpos : ∀ x ∈ T, 1 ≤ x := fun x hx ↦ by
      simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | heq <;> omega
    have hle : ∀ x ∈ T, x ≤ q := fun x hx ↦ by
      simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | heq <;> omega
    have hlen : T.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
      rw [hceil]
      simp only [T, List.length_cons, List.length_append, List.length_nil, hmid_len, hback_len]
      omega
    have hs1_lt : s + 1 < T.length := by
      simp only [T, List.length_cons, List.length_append, List.length_nil, hmid_len, hback_len]
      omega
    have hT0 : T[0] = q := rfl
    have hTs1 : T[s + 1] = q := by
      dsimp only [T]
      rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
      simp [hmid_len]
    have hb0 : blockStart T 0 = 0 := blockStart_zero T
    have hbs1 : blockStart T (s + 1) = (s + 1) * q := by
      dsimp only [T]
      rw [blockStart_cons_succ q _ (by simp [hmid_len]), blockStart_replicate_append]
      ring
    have hgap_fwd : q ≤ blockStart T (s + 1) - (blockStart T 0 + T[0]) := by
      rw [hb0, hT0, hbs1]
      have : 2 * q ≤ (s + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hgap_bwd : q ≤ k - (blockStart T (s + 1) + T[s + 1]) + blockStart T 0 := by
      rw [hb0, hTs1, hbs1]
      have hms : 1 ≤ m - s - 2 := by omega
      have : 1 * q ≤ (m - s - 2) * q := Nat.mul_le_mul_right q hms
      have hmul : (s + 1) * q + (m - s - 2) * q + q = m * q := by
        calc (s + 1) * q + (m - s - 2) * q + q = (s + (m - s - 2) + 2) * q := by ring
          _ = m * q := by rw [hm_eq]
      omega
    have hpsi := psi_sum_range_eq_zero hq2 hqk hb_eq 0 hsum hpos hle hlen (by omega : 0 < s + 1)
      hs1_lt hgap_fwd hgap_bwd
    simpa only [hT0, hTs1, hb0, hbs1, zero_add] using hpsi
  have hrow_q_sub_1 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 →
      ∑ γ ∈ Finset.range q,
        b (zmodEdge hk ((q - 1 : ℕ) : ZMod k) ((((s + 1) * q + γ : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm
    have hqr : q = (q - 2 + 1) + 1 := by omega
    conv_lhs => arg 1; rw [hqr]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : (((s + 1) * q + 0 : ℕ) : ZMod k) =
        ((q - 1 : ℕ) : ZMod k) + ((s * q + 1 : ℕ) : ZMod k) := by
      have hnat : (s + 1) * q + 0 = (q - 1) + (s * q + 1) := by
        calc (s + 1) * q + 0 = s * q + q := by ring
          _ = (q - 1) + (s * q + 1) := by omega
      rw [hnat, Nat.cast_add]
    have hlast : (((s + 1) * q + (q - 2 + 1) : ℕ) : ZMod k) =
        ((q - 1 : ℕ) : ZMod k) + (((s + 1) * q : ℕ) : ZMod k) := by
      have hnat : (s + 1) * q + (q - 2 + 1) = (q - 1) + (s + 1) * q := by omega
      rw [hnat, Nat.cast_add]
    have hmid :
        (∑ x ∈ Finset.range (q - 2),
          b (zmodEdge hk ((q - 1 : ℕ) : ZMod k) ((((s + 1) * q + (x + 1) : ℕ) : ZMod k)))) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hnat : (s + 1) * q + (t + 1) = (q - 1) + (s * q + (t + 2)) := by
        calc (s + 1) * q + (t + 1) = s * q + q + (t + 1) := by ring
          _ = (q - 1) + (s * q + (t + 2)) := by omega
      have heq : (((s + 1) * q + (t + 1) : ℕ) : ZMod k) =
          ((q - 1 : ℕ) : ZMod k) + ((s * q + (t + 2) : ℕ) : ZMod k) := by
        rw [hnat, Nat.cast_add]
      rw [heq]
      exact hmid_zero s hs1 hsm ((q - 1 : ℕ) : ZMod k) t ht
    rw [hmid, zero_add, h0, hlast, hc_one s hs1 hsm _, hc_const s hs1 hsm _]
    ring
  have hrow_part1 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → ∀ α ∈ Finset.range (q - 1),
      ∑ x ∈ Finset.range α,
        b (zmodEdge hk (α : ZMod k) ((((s + 1) * q + x : ℕ) : ZMod k))) = 0 := by
    intro s hs1 hsm α hα
    rw [Finset.mem_range] at hα
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [Finset.mem_range] at hγ
    have hnat : (s + 1) * q + γ = α + (s * q + ((q - (α - γ) - 2) + 2)) := by
      have hle_q : α - γ + 2 ≤ q := by omega
      calc (s + 1) * q + γ = s * q + q + γ := by ring
        _ = α + (s * q + ((q - (α - γ) - 2) + 2)) := by omega
    have heq : (((s + 1) * q + γ : ℕ) : ZMod k) =
        (α : ZMod k) + ((s * q + ((q - (α - γ) - 2) + 2) : ℕ) : ZMod k) := by
      rw [hnat, Nat.cast_add]
    rw [heq]
    exact hmid_zero s hs1 hsm (α : ZMod k) (q - (α - γ) - 2) (Finset.mem_range.mpr (by omega))
  have hrow_lt : ∀ s : ℕ, 1 ≤ s → s ≤ m - 4 → ∀ α ∈ Finset.range (q - 1),
      ∑ γ ∈ Finset.range q,
        b (zmodEdge hk (α : ZMod k) ((((s + 1) * q + γ : ℕ) : ZMod k))) =
        c s - c (s + 1) := by
    intro s hs1 hsm4 α hα
    have hα_lt := Finset.mem_range.mp hα
    have hq_add : q = α + (q - α) := by omega
    have hqa : q - α = ((q - 2 - α) + 1) + 1 := by omega
    conv_lhs => arg 1; rw [hq_add]
    rw [Finset.sum_range_add, hrow_part1 s hs1 (by omega) α hα, zero_add]
    conv_lhs => arg 1; rw [hqa]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (((s + 1) * q + (α + 0) : ℕ) : ZMod k) =
        (α : ZMod k) + (((s + 1) * q : ℕ) : ZMod k) := by
      have hnat : (s + 1) * q + (α + 0) = α + (s + 1) * q := by omega
      rw [hnat, Nat.cast_add]
    have h1 : (((s + 1) * q + (α + (0 + 1)) : ℕ) : ZMod k) =
        (α : ZMod k) + (((s + 1) * q + 1 : ℕ) : ZMod k) := by
      have hnat : (s + 1) * q + (α + (0 + 1)) = α + ((s + 1) * q + 1) := by omega
      rw [hnat, Nat.cast_add]
    have hrest :
        (∑ k_1 ∈ Finset.range (q - 2 - α),
          b (zmodEdge hk (α : ZMod k)
            ((((s + 1) * q + (α + (k_1 + 1 + 1)) : ℕ) : ZMod k)))) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hnat : (s + 1) * q + (α + (t + 1 + 1)) = α + ((s + 1) * q + (t + 2)) := by omega
      have heq : (((s + 1) * q + (α + (t + 1 + 1)) : ℕ) : ZMod k) =
          (α : ZMod k) + (((s + 1) * q + (t + 2) : ℕ) : ZMod k) := by
        rw [hnat, Nat.cast_add]
      rw [heq]
      exact hmid_zero (s + 1) (by omega) (by omega) (α : ZMod k) t
        (Finset.mem_range.mpr (by omega))
    rw [hrest, zero_add, h0, h1, hc_const s hs1 (by omega) _,
      hc_one (s + 1) (by omega) (by omega) _]
    ring
  have hc_step : ∀ s : ℕ, 1 ≤ s → s ≤ m - 4 → c (s + 1) = c s := by
    intro s hs1 hsm4
    have hS := hShift s hs1 (by omega)
    have hq_rw : q = (q - 1) + 1 := by omega
    conv_lhs at hS => arg 1; rw [hq_rw]
    rw [Finset.sum_range_succ, hrow_q_sub_1 s hs1 (by omega), add_zero] at hS
    have hcon := Finset.sum_congr rfl (hrow_lt s hs1 hsm4)
    rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hsub0 : c s - c (s + 1) = 0 := (mul_eq_zero.mp hS).resolve_left hq1_pos.ne'
    linarith
  have hc_eq_c1 : ∀ s : ℕ, 1 ≤ s → s ≤ m - 3 → c s = c 1 := by
    intro s hs1 hsm
    induction s, hs1 using Nat.le_induction with
    | base => rfl
    | succ s' hs' ih =>
      rw [hc_step s' hs' (by omega), ih (by omega)]
  have hrow_last : ∀ α ∈ Finset.range (q - 1),
      ∑ γ ∈ Finset.range q,
        b (zmodEdge hk (α : ZMod k) ((((m - 3 + 1) * q + γ : ℕ) : ZMod k))) =
        c (m - 3) + c 1 := by
    intro α hα
    have hα_lt := Finset.mem_range.mp hα
    have hq_add : q = α + (q - α) := by omega
    have hqa : q - α = ((q - 2 - α) + 1) + 1 := by omega
    conv_lhs => arg 1; rw [hq_add]
    rw [Finset.sum_range_add, hrow_part1 (m - 3) (by omega) le_rfl α hα, zero_add]
    conv_lhs => arg 1; rw [hqa]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hk_zero : ((m * q + 1 : ℕ) : ZMod k) = 0 := by rw [← hk_eq, ZMod.natCast_self]
    have h0 : (((m - 3 + 1) * q + (α + 0) : ℕ) : ZMod k) =
        (α : ZMod k) + (((m - 3 + 1) * q : ℕ) : ZMod k) := by
      have hnat : (m - 3 + 1) * q + (α + 0) = α + (m - 3 + 1) * q := by omega
      rw [hnat, Nat.cast_add]
    have h1_symm :
        b (zmodEdge hk (α : ZMod k) ((((m - 3 + 1) * q + (α + (0 + 1)) : ℕ) : ZMod k))) =
        c 1 := by
      rw [zmodEdge_symm]
      let y₀ : ZMod k := (((m - 3 + 1) * q + (α + (0 + 1)) : ℕ) : ZMod k)
      have hy_eq : (α : ZMod k) = y₀ + (((1 + 1) * q : ℕ) : ZMod k) := by
        dsimp only [y₀]
        have hnat : ((m - 3 + 1) * q + (α + (0 + 1))) + (1 + 1) * q = α + (m * q + 1) := by
          have hm_add : (m - 3 + 1) + 2 = m := by omega
          calc ((m - 3 + 1) * q + (α + (0 + 1))) + (1 + 1) * q
              = ((m - 3 + 1) + 2) * q + α + 1 := by ring
            _ = m * q + α + 1 := by rw [hm_add]
            _ = α + (m * q + 1) := by omega
        have hcast :
            ((((m - 3 + 1) * q + (α + (0 + 1))) + (1 + 1) * q : ℕ) : ZMod k) =
            (α : ZMod k) := by
          rw [hnat, Nat.cast_add, hk_zero, add_zero]
        push_cast at hcast ⊢
        exact hcast.symm
      rw [hy_eq]
      exact hc_const 1 le_rfl (by omega) y₀
    have hrest :
        (∑ k_1 ∈ Finset.range (q - 2 - α),
          b (zmodEdge hk (α : ZMod k)
            ((((m - 3 + 1) * q + (α + (k_1 + 1 + 1)) : ℕ) : ZMod k)))) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [zmodEdge_symm]
      let y₀ : ZMod k := (((m - 3 + 1) * q + (α + (t + 1 + 1)) : ℕ) : ZMod k)
      have hy_eq : (α : ZMod k) = y₀ + ((1 * q + ((q - t - 3) + 2) : ℕ) : ZMod k) := by
        dsimp only [y₀]
        have hnat :
            ((m - 3 + 1) * q + (α + (t + 1 + 1))) + (1 * q + ((q - t - 3) + 2)) =
            α + (m * q + 1) := by
          have hm_add : (m - 3 + 1) + 2 = m := by omega
          have hqt : (t + 1 + 1) + ((q - t - 3) + 2) = q + 1 := by omega
          calc ((m - 3 + 1) * q + (α + (t + 1 + 1))) + (1 * q + ((q - t - 3) + 2))
              = (m - 3 + 1) * q + 1 * q + α + ((t + 1 + 1) + ((q - t - 3) + 2)) := by ring
            _ = (m - 3 + 1) * q + 1 * q + α + (q + 1) := by rw [hqt]
            _ = ((m - 3 + 1) + 2) * q + α + 1 := by ring
            _ = m * q + α + 1 := by rw [hm_add]
            _ = α + (m * q + 1) := by omega
        have hcast :
            ((((m - 3 + 1) * q + (α + (t + 1 + 1))) + (1 * q + ((q - t - 3) + 2)) : ℕ) :
              ZMod k) = (α : ZMod k) := by
          rw [hnat, Nat.cast_add, hk_zero, add_zero]
        push_cast at hcast ⊢
        exact hcast.symm
      rw [hy_eq]
      exact hmid_zero 1 le_rfl (by omega) y₀ (q - t - 3) (Finset.mem_range.mpr (by omega))
    rw [hrest, zero_add, h0, hc_const (m - 3) (by omega) le_rfl _, h1_symm]
    ring
  have hc1_zero : c 1 = 0 := by
    have hS := hShift (m - 3) (by omega) le_rfl
    have hq_rw : q = (q - 1) + 1 := by omega
    conv_lhs at hS => arg 1; rw [hq_rw]
    rw [Finset.sum_range_succ, hrow_q_sub_1 (m - 3) (by omega) le_rfl, add_zero] at hS
    have hcon := Finset.sum_congr rfl hrow_last
    rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hsum0 : c (m - 3) + c 1 = 0 := (mul_eq_zero.mp hS).resolve_left hq1_pos.ne'
    rw [hc_eq_c1 (m - 3) (by omega) le_rfl] at hsum0
    linarith
  intro s hs1 hsm i
  have hcs : c s = 0 := by rw [hc_eq_c1 s hs1 hsm, hc1_zero]
  exact ⟨by rw [hc_const s hs1 hsm i, hcs], by rw [hc_one s hs1 hsm i, hcs, neg_zero]⟩

/-- Vanishing of long chords $q + 1 \le p \le k / 2$ when $k = m q + 1$ and $m \ge 4$. -/
theorem b_long_chord_m_ge_four_eq_zero {k q m : ℕ} (hq2 : 2 ≤ q) (hm4 : 4 ≤ m)
    (hk_eq : k = m * q + 1) {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by nlinarith : 2 * q ≤ k) ⬝ᵥ partitionVec P =
        qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) {p : ℕ} (hp_lo : q + 1 ≤ p) (hp_hi : 2 * p ≤ k)
    (hp0 : (p : ZMod k) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    b (chordEdge (by nlinarith : 2 ≤ k) i (p : ZMod k) hp0) = 0 := by
  let hk : 2 ≤ k := by nlinarith
  have hp_le_max : p ≤ (m - 2) * q := by
    by_contra hp_gt
    have h1 : (m - 2) * q + 1 ≤ p := by omega
    have h2 : 2 * ((m - 2) * q + 1) ≤ m * q + 1 := by omega
    have h3 : (m - 2) * q + 2 * q = m * q := by
      have hm2 : m - 2 + 2 = m := by omega
      calc (m - 2) * q + 2 * q = (m - 2 + 2) * q := by ring
        _ = m * q := by rw [hm2]
    nlinarith
  let s := (p - 1) / q
  let j := (p - 1) % q + 1
  have hp_decomp : p = s * q + j := by
    have hdm := Nat.div_add_mod (p - 1) q
    rw [mul_comm] at hdm
    dsimp only [s, j]
    omega
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := Nat.lt_one_iff.mp (not_le.mp hs0)
    have hj_le : j ≤ q := by
      have := Nat.mod_lt (p - 1) (by omega : 0 < q)
      dsimp only [j]; omega
    rw [hs_eq, zero_mul, zero_add] at hp_decomp
    omega
  have hsm : s ≤ m - 3 := by
    by_contra hs_gt
    have hs_ge : m - 2 ≤ s := by
      have hlt : m - 3 < s := not_le.mp hs_gt
      omega
    have hj_ge : 1 ≤ j := by dsimp only [j]; omega
    have : (m - 2) * q ≤ s * q := Nat.mul_le_mul_right q hs_ge
    omega
  have hj_le_q : j ≤ q := by
    have := Nat.mod_lt (p - 1) (by omega : 0 < q)
    dsimp only [j]; omega
  have hq_one := b_sq_add_q_and_one_eq_zero hq2 hm4 hk_eq hb_eq s hs1 hsm i
  by_cases hj1 : j = 1
  · rw [← zmodEdge_add hk i (p : ZMod k) hp0, hp_decomp, hj1]
    exact hq_one.2
  · by_cases hjq : j = q
    · have hp_sq : p = (s + 1) * q := by rw [hp_decomp, hjq]; ring
      rw [← zmodEdge_add hk i (p : ZMod k) hp0, hp_sq]
      exact hq_one.1
    · have hj2 : 2 ≤ j := by dsimp only [j] at hj1 ⊢; omega
      have hjq1 : j ≤ q - 1 := by omega
      have hp0' : ((s * q + j : ℕ) : ZMod k) ≠ 0 := hp_decomp ▸ hp0
      have hzero := b_sq_add_j_eq_zero hq2 hm4 hk_eq hb_eq i hs1 hsm hj2 hjq1 hp0'
      have hch : chordEdge hk i (p : ZMod k) hp0 =
          chordEdge (by nlinarith : 2 ≤ k) i ((s * q + j : ℕ) : ZMod k) hp0' := by
        congr 1; exact congrArg Nat.cast hp_decomp
      rwa [hch]

/-- Unified vanishing of all long chords $q + 1 \le p \le k / 2$ under Conditions `(i)` and `(ii)`
of Theorem `thm:main-theorem`. -/
theorem b_long_chord_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk_mod : k % q = 1) (hcond2 : k = 3 * q + 1 → q = 3 ∨ Even q)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) {p : ℕ} (hp_lo : q + 1 ≤ p) (hp_hi : 2 * p ≤ k)
    (hp0 : (p : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    b (chordEdge (by omega : 2 ≤ k) i (p : ZMod k) hp0) = 0 := by
  obtain ⟨m, hk_eq, hm2, _⟩ := mod_one_div_decomp hq2 hqk hk_mod
  rcases lt_trichotomy m 3 with hm_lt3 | rfl | hm_gt3
  · have hm_eq2 : m = 2 := by omega
    subst hm_eq2
    omega
  · rcases hcond2 hk_eq with rfl | hq_even
    · subst hk_eq
      exact b_long_chord_m3_q3_eq_zero hb_eq i (by omega) (by omega) hp0
    · exact b_long_chord_m3_even_eq_zero hq2 hq_even hk_eq hb_eq i hp_lo hp_hi hp0
  · exact b_long_chord_m_ge_four_eq_zero hq2 (by omega : 4 ≤ m) hk_eq hb_eq i hp_lo hp_hi hp0

end CaseMGeFour

/-! ### 4. Proof-level discrepancy witnesses for `chorded-cycles.tex` lines 331–335 -/

section ErratumThreeWitnesses

/-- First witness for `chorded-cycles.tex` lines 331–335 (`q = 2, m = 4, k = 9, s = 1`): the fourth
size tuple `[1, 2, 1, 3, 2]` has entry `3 > q` and fails to attain equality in the $2$-chorded
$9$-cycle inequality ($3 < 4$). -/
theorem long_chord_sq_add_q_tuple_not_kq_feasible_q2 :
    let sizes : List ℕ := [1, 2, 1, 3, 2]
    sizes.sum = 9 ∧
    (∃ x ∈ sizes, 2 < x) ∧
    qChordedCycleVec 9 2 (by omega) (by omega) ⬝ᵥ
        partitionVec (cyclicPartition (by omega : 2 ≤ 9) 0 sizes) <
      qChordedCycleRHS 9 2 := by
  dsimp only
  refine ⟨by decide, ⟨3, by decide, by omega⟩, ?_⟩
  let hk : 2 ≤ 9 := by omega
  let hq0 : ((2 : ℕ) : ZMod 9) ≠ 0 := by decide
  let P := cyclicPartition hk 0 [1, 2, 1, 3, 2]
  change qChordedCycleVec 9 2 (by omega) (by omega) ⬝ᵥ partitionVec P < qChordedCycleRHS 9 2
  have hceil : Nat.ceil (((9 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 5 :=
    ceil_div_mul_add_one (m := 4) (by omega) (by omega) rfl
  rw [qChordedCycleVec_dotProduct (by omega) (by omega) hk hq0, qChordedCycleRHS_def, hceil]
  have hidx_iff : ∀ u v : ZMod 9,
      inSamePart P (zmodFin hk u) (zmodFin hk v) ↔
        listBlockIdx [1, 2, 1, 3, 2] u.val = listBlockIdx [1, 2, 1, 3, 2] v.val := fun u v ↦ by
    dsimp only [P]
    rw [inSamePart_cyclicPartition]
    have hu : cyclicOffset hk 0 (zmodFin hk u) = u.val := by
      have h := cyclicOffset_add_natCast hk (0 : ZMod 9) (ZMod.val_lt u)
      simpa only [zero_add, ZMod.natCast_zmod_val] using h
    have hv : cyclicOffset hk 0 (zmodFin hk v) = v.val := by
      have h := cyclicOffset_add_natCast hk (0 : ZMod 9) (ZMod.val_lt v)
      simpa only [zero_add, ZMod.natCast_zmod_val] using h
    rw [hu, hv]
  have hval_cyc : ∀ j : ZMod 9,
      partitionVec P (cycleEdge hk j) = if j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 7 then 1 else 0 := by
    intro j
    rw [cycleEdge_def, chordEdge_def, partitionVec_edgePair]
    refine if_congr (by rw [hidx_iff]; revert j; decide) rfl rfl
  have hval_chd : ∀ j : ZMod 9,
      partitionVec P (chordEdge hk j ((2 : ℕ) : ZMod 9) hq0) = if j = 4 then 1 else 0 := by
    intro j
    rw [chordEdge_def, partitionVec_edgePair]
    refine if_congr (by rw [hidx_iff]; revert j; decide) rfl rfl
  simp_rw [hval_cyc, hval_chd]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hc1 : #{x : ZMod 9 | x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 7} = 4 := by decide
  have hc2 : #{x : ZMod 9 | x = 4} = 1 := by decide
  rw [hc1, hc2]
  norm_num

private lemma eval_single17 (T : List ℕ) (hsum : T.sum = 17) (hlen : 2 < T.length)
    (h0_lt : 0 < T.length) :
    let hk : 2 ≤ 17 := by omega
    let b : CompleteEdge 17 → ℝ := Pi.single (zmodEdge hk 14 8) 1
    let psi : CompleteEdge 17 → ℝ :=
      partitionVec (mergedCyclicPartition hk 14 T 0 2) - partitionVec (cyclicPartition hk 14 T)
    b ⬝ᵥ psi =
      ∑ α ∈ Finset.range (T[0]'h0_lt), ∑ γ ∈ Finset.range (T[2]'hlen),
        b (zmodEdge hk (14 + ((blockStart T 0 + α : ℕ) : ZMod 17))
          (14 + ((blockStart T 2 + γ : ℕ) : ZMod 17))) := by
  intro hk b psi
  rw [dotProduct_mergedCyclicPartition_sub hk 14 hsum (by omega : 0 < 2) hlen b,
    sum_cyclicBlock hk 14 hsum h0_lt]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact sum_cyclicBlock hk 14 hsum hlen
    (fun v ↦ b (zmodEdge hk (14 + ((blockStart T 0 + α : ℕ) : ZMod 17)) v))

/-- Second witness for `chorded-cycles.tex` lines 331–335 (`q = 4, m = 4, k = 17, s = 1, i = 0`,
so $i - q + 1 = 14$): even when all four tuples `[4, 4, 4, 1, 4]`, `[3, 4, 4, 2, 4]`,
`[4, 4, 3, 2, 4]`, and `[3, 4, 3, 3, 4]` are $kq$-feasible, the 4-term $\psi$-combination merging
blocks `0` and `2` evaluates on $b = e_{\{14, 8\}}$ to $1 \ne 0 = b_{\{0, 8\}}$. -/
theorem long_chord_sq_add_q_formula_counterexample :
    let hk : 2 ≤ 17 := by omega
    let i₀ : ZMod 17 := (0 : ZMod 17) - 4 + 1
    let T₁ : List ℕ := [4, 4, 4, 1, 4]
    let T₂ : List ℕ := [3, 4, 4, 2, 4]
    let T₃ : List ℕ := [4, 4, 3, 2, 4]
    let T₄ : List ℕ := [3, 4, 3, 3, 4]
    let psi (T : List ℕ) : CompleteEdge 17 → ℝ :=
      partitionVec (mergedCyclicPartition hk i₀ T 0 2) - partitionVec (cyclicPartition hk i₀ T)
    let b : CompleteEdge 17 → ℝ := Pi.single (zmodEdge hk 14 8) 1
    b ⬝ᵥ psi T₁ - b ⬝ᵥ psi T₂ - b ⬝ᵥ psi T₃ + b ⬝ᵥ psi T₄ = 1 ∧
      b (zmodEdge hk 0 8) = 0 := by
  intro hk i₀ T₁ T₂ T₃ T₄ psi b
  have hi₀ : i₀ = 14 := by decide
  have hpsi_rw : ∀ T : List ℕ, psi T =
      partitionVec (mergedCyclicPartition hk 14 T 0 2) - partitionVec (cyclicPartition hk 14 T) :=
    fun T ↦ by dsimp only [psi]; rw [hi₀]
  have hb_ne : ∀ u v : ZMod 17, u ≠ v →
      (zmodEdge hk u v = zmodEdge hk 14 8 ↔ (u = 14 ∧ v = 8) ∨ (u = 8 ∧ v = 14)) := by
    intro u v huv
    rw [zmodEdge_of_ne hk huv, zmodEdge_of_ne hk (by decide : (14 : ZMod 17) ≠ 8),
      edgePair_eq_iff]
    simp only [(zmodFin hk).injective.eq_iff]
  have hterm : ∀ x y : ZMod 17, x ≠ y →
      b (zmodEdge hk x y) =
        ((if (x = 14 ∧ y = 8) ∨ (x = 8 ∧ y = 14) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    intro x y hxy
    dsimp only [b]
    simp only [Pi.single_apply, hb_ne x y hxy]
    split_ifs <;> norm_num
  have hbox_eval : ∀ r c s : ℕ, r ≤ 4 → c ≤ 4 → (s = 7 ∨ s = 8) →
      (∑ α ∈ Finset.range r, ∑ γ ∈ Finset.range c,
        b (zmodEdge hk (14 + ((0 + α : ℕ) : ZMod 17)) (14 + ((s + γ : ℕ) : ZMod 17)))) =
      ((∑ α ∈ Finset.range r, ∑ γ ∈ Finset.range c,
        (if ((14 + ((0 + α : ℕ) : ZMod 17) = 14 ∧ 14 + ((s + γ : ℕ) : ZMod 17) = 8) ∨
            (14 + ((0 + α : ℕ) : ZMod 17) = 8 ∧ 14 + ((s + γ : ℕ) : ZMod 17) = 14))
        then (1 : ℕ) else 0 : ℕ) : ℕ) : ℝ) := by
    intro r c s hr hc hs
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Finset.mem_range] at hα hγ
    refine hterm _ _ ?_
    intro heq
    have hdiff : ((s + γ - α : ℕ) : ZMod 17) = 0 := by
      have hcast := add_left_cancel heq
      have hnat : (0 + α) + (s + γ - α) = s + γ := by omega
      have hadd : ((0 + α : ℕ) : ZMod 17) + ((s + γ - α : ℕ) : ZMod 17) =
          ((0 + α : ℕ) : ZMod 17) := by
        rw [← Nat.cast_add, hnat, hcast]
      exact add_left_cancel (hadd.trans (add_zero _).symm)
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hdiff
  have he1 : b ⬝ᵥ psi T₁ = 1 := by
    rw [hpsi_rw, eval_single17 T₁ (by decide) (by decide) (by decide)]
    change ∑ α ∈ Finset.range 4, ∑ γ ∈ Finset.range 4,
      b (zmodEdge hk (14 + ((0 + α : ℕ) : ZMod 17)) (14 + ((8 + γ : ℕ) : ZMod 17))) = 1
    rw [hbox_eval 4 4 8 le_rfl le_rfl (Or.inr rfl)]
    exact_mod_cast (by decide : (∑ α ∈ Finset.range 4, ∑ γ ∈ Finset.range 4,
      if ((14 + ((0 + α : ℕ) : ZMod 17) = 14 ∧ 14 + ((8 + γ : ℕ) : ZMod 17) = 8) ∨
          (14 + ((0 + α : ℕ) : ZMod 17) = 8 ∧ 14 + ((8 + γ : ℕ) : ZMod 17) = 14))
      then (1 : ℕ) else 0) = 1)
  have he2 : b ⬝ᵥ psi T₂ = 0 := by
    rw [hpsi_rw, eval_single17 T₂ (by decide) (by decide) (by decide)]
    change ∑ α ∈ Finset.range 3, ∑ γ ∈ Finset.range 4,
      b (zmodEdge hk (14 + ((0 + α : ℕ) : ZMod 17)) (14 + ((7 + γ : ℕ) : ZMod 17))) = 0
    rw [hbox_eval 3 4 7 (by omega) le_rfl (Or.inl rfl)]
    exact_mod_cast (by decide : (∑ α ∈ Finset.range 3, ∑ γ ∈ Finset.range 4,
      if ((14 + ((0 + α : ℕ) : ZMod 17) = 14 ∧ 14 + ((7 + γ : ℕ) : ZMod 17) = 8) ∨
          (14 + ((0 + α : ℕ) : ZMod 17) = 8 ∧ 14 + ((7 + γ : ℕ) : ZMod 17) = 14))
      then (1 : ℕ) else 0) = 0)
  have he3 : b ⬝ᵥ psi T₃ = 0 := by
    rw [hpsi_rw, eval_single17 T₃ (by decide) (by decide) (by decide)]
    change ∑ α ∈ Finset.range 4, ∑ γ ∈ Finset.range 3,
      b (zmodEdge hk (14 + ((0 + α : ℕ) : ZMod 17)) (14 + ((8 + γ : ℕ) : ZMod 17))) = 0
    rw [hbox_eval 4 3 8 le_rfl (by omega) (Or.inr rfl)]
    exact_mod_cast (by decide : (∑ α ∈ Finset.range 4, ∑ γ ∈ Finset.range 3,
      if ((14 + ((0 + α : ℕ) : ZMod 17) = 14 ∧ 14 + ((8 + γ : ℕ) : ZMod 17) = 8) ∨
          (14 + ((0 + α : ℕ) : ZMod 17) = 8 ∧ 14 + ((8 + γ : ℕ) : ZMod 17) = 14))
      then (1 : ℕ) else 0) = 0)
  have he4 : b ⬝ᵥ psi T₄ = 0 := by
    rw [hpsi_rw, eval_single17 T₄ (by decide) (by decide) (by decide)]
    change ∑ α ∈ Finset.range 3, ∑ γ ∈ Finset.range 3,
      b (zmodEdge hk (14 + ((0 + α : ℕ) : ZMod 17)) (14 + ((7 + γ : ℕ) : ZMod 17))) = 0
    rw [hbox_eval 3 3 7 (by omega) (by omega) (Or.inl rfl)]
    exact_mod_cast (by decide : (∑ α ∈ Finset.range 3, ∑ γ ∈ Finset.range 3,
      if ((14 + ((0 + α : ℕ) : ZMod 17) = 14 ∧ 14 + ((7 + γ : ℕ) : ZMod 17) = 8) ∨
          (14 + ((0 + α : ℕ) : ZMod 17) = 8 ∧ 14 + ((7 + γ : ℕ) : ZMod 17) = 14))
      then (1 : ℕ) else 0) = 0)
  have hb08 : b (zmodEdge hk 0 8) = 0 := by
    rw [hterm 0 8 (by decide)]
    exact_mod_cast (by decide :
      (if ((0 : ZMod 17) = 14 ∧ (8 : ZMod 17) = 8) ∨ ((0 : ZMod 17) = 8 ∧ (8 : ZMod 17) = 14)
        then (1 : ℕ) else 0) = 0)
  exact ⟨by linarith, hb08⟩

end ErratumThreeWitnesses

end Papers.arxiv_2411_03407
