module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import Papers.arxiv_2410_21437.FeketeHille

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Counterexamples for Source Discrepancies in `arXiv:2410.21437`

This module formalizes under standard Lean axioms genuine counterexamples on canonical
mathematical carriers satisfying all standing assumptions of Angshuman R. Goswami, *Revisiting
Fekete's Lemma, Subadditive and Periodic Sequences* (`arXiv:2410.21437`), documenting two
mathematical discrepancies in the paper's stated theorems:

1. **Unconditional Hille subadditive theorem (Section 2)**: the paper states Hille's subadditive
   theorem for every subadditive function $f : [1, \infty) \to \mathbb{R}$ without a regularity
   or local upper-boundedness assumption and without a lower-boundedness hypothesis for a finite
   real limit.
   * `neg_sq_subadditiveOnIci`, `neg_sq_continuousOn_Ici`, `tendsto_ereal_neg_sq_div_bot`, and
     `not_tendsto_real_neg_sq_div` show that $f(x) = -x^2$ is continuous and subadditive on
     $[1, \infty)$, yet $f(x) / x = -x$ diverges to $-\infty$ and has no finite limit in
     $\mathbb{R}$ (and `sInf_neg_sq_div_eq_zero` notes the resulting totalization mismatch).
   * `exists_additive_subadditiveOnIci_no_ereal_limit` and `exists_subadditiveOnIci_no_real_limit`
     construct, via a Hamel basis of $\mathbb{R} \mathbin{/} \mathrm{span}_{\mathbb{Q}}\{1\}$
     over $\mathbb{Q}$, a globally additive (hence subadditive on $[1, \infty)$) function $f$
     with $f(1) = 0$ and $f(\sqrt{2}) = -1$, so $f(x)/x$ equals $0$ along $x_n = n + 1$ and
     converges to $-1/\sqrt{2} < 0$ along $y_n = 1 + (n + 1)\sqrt{2}$. Hence $f(x)/x$ fails to
     converge even in $\overline{\mathbb{R}}$, and in particular cannot be bounded above on $[1, 2]$
     (`not_bddAbove_Icc_of_exists_no_ereal_limit`).

2. **Constant-subsequence characterization of periodic sequences (Section 5)**: the paper
   introduces the merger symbol $\bigvee_{i=1}^L$ via Euclidean round-robin residue extraction
   $n = i + kL$, while its proof merges equal-value residue classes into $\ell \le L$ constant
   subsequences.
   * Under arbitrary order-preserving partition mergers (allowing $\ell \le L$ in the forward
     direction), the converse fails: `nonperiodic_partition_counterexample` shows that
     $u_1 = 0$, $u_{2m} = 0$, $u_{2m+1} = 1$ ($m \ge 1$) partitions $[1, \infty) \cap \mathbb{N}$
     into $L = 2$ pairwise value-disjoint constant infinite subsequences yet is not $2$-periodic
     (indeed not $L$-periodic for any $L > 0$, `nonperiodic_partition_not_periodic_any_period`).
   * Under strict Euclidean round-robin extraction, the forward claim fails to permit
     $\ell < L$ or value-disjointness when values repeat in a period:
     `periodic_three_no_interleaved_two_counterexample` shows that
     $u = (1, 1, 0, 1, 1, 0, \dots)$ has period $3$ but admits no constant round-robin
     representation of length $\ell < 3$, `periodic_three_no_disjoint_interleaved_le_three`
     shows it admits no value-disjoint constant round-robin representation for any
     $1 \le \ell \le 3$, and `const_one_two_interleaved_not_disjoint` shows that even the
     constant sequence $u_n = 1$ (of period $2$) has non-disjoint round-robin subsequences of
     length $2$.

## Main declarations

* `Papers.arxiv_2410_21437.neg_sq_subadditiveOnIci`
* `Papers.arxiv_2410_21437.neg_sq_continuousOn_Ici`
* `Papers.arxiv_2410_21437.not_tendsto_real_neg_sq_div`
* `Papers.arxiv_2410_21437.exists_additive_subadditiveOnIci_no_ereal_limit`
* `Papers.arxiv_2410_21437.exists_subadditiveOnIci_no_real_limit`
* `Papers.arxiv_2410_21437.nonperiodic_partition_counterexample`
* `Papers.arxiv_2410_21437.periodic_three_no_interleaved_two_counterexample`
* `Papers.arxiv_2410_21437.const_one_two_interleaved_not_disjoint`

## Source correspondence

Counterexamples to statements in `main.tex`:

* Section 2 (Hille's subadditive theorem, lines 292--293) --- `neg_sq_subadditiveOnIci`,
  `neg_sq_continuousOn_Ici`, `not_tendsto_real_neg_sq_div`,
  `exists_additive_subadditiveOnIci_no_ereal_limit`, `exists_subadditiveOnIci_no_real_limit`.
* Section 5 (constant-subsequence characterization of periodic sequences, lines 494--541) ---
  `nonperiodic_partition_counterexample`, `periodic_three_no_interleaved_two_counterexample`,
  `const_one_two_interleaved_not_disjoint`.
-/

public section

namespace Papers.arxiv_2410_21437

open Filter Set
open scoped Topology

/-! ### 1. Counterexamples for Hille's subadditive theorem without regularity or lower bounds -/

section HilleErrata

/-- The function $f(x) = -x^2$ is subadditive on $[1, \infty)$. -/
theorem neg_sq_subadditiveOnIci : SubadditiveOnIci (fun x : ℝ ↦ -x ^ 2) := by
  intro x hx y hy
  simp only [mem_Ici] at hx hy
  nlinarith

/-- The function $f(x) = -x^2$ is continuous on $[1, \infty)$. -/
theorem neg_sq_continuousOn_Ici : ContinuousOn (fun x : ℝ ↦ -x ^ 2) (Ici 1) :=
  ((continuous_id.pow 2).neg).continuousOn

/-- For $f(x) = -x^2$, the normalized ratio $f(x) / x$ diverges to $-\infty$ in
$\overline{\mathbb{R}}$ as $x \to \infty$. -/
theorem tendsto_ereal_neg_sq_div_bot :
    Tendsto (fun x : ℝ ↦ (((-x ^ 2) / x : ℝ) : EReal)) atTop (𝓝 ⊥) := by
  rw [EReal.tendsto_coe_nhds_bot_iff, tendsto_atBot]
  intro b
  refine (eventually_ge_atTop (max 1 (-b))).mono fun x hx ↦ ?_
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxb : -b ≤ x := (le_max_right _ _).trans hx
  have hx0 : x ≠ 0 := by linarith
  have hdiv : (-x ^ 2) / x = -x := by
    field_simp [hx0]
  rw [hdiv]
  linarith

/-- The normalized ratio $(-x^2) / x$ is not bounded below on $[1, \infty)$. -/
theorem not_bddBelow_neg_sq_div : ¬ BddBelow ((fun x : ℝ ↦ (-x ^ 2) / x) '' Ici 1) := by
  rintro ⟨b, hb⟩
  set x : ℝ := max 1 (1 - b)
  have hx1 : x ∈ Ici (1 : ℝ) := le_max_left 1 (1 - b)
  have hx0 : x ≠ 0 := by linarith [mem_Ici.mp hx1]
  have hmem : b ≤ (-x ^ 2) / x := hb ⟨x, hx1, rfl⟩
  have hdiv : (-x ^ 2) / x = -x := by field_simp [hx0]
  have hxb : 1 - b ≤ x := le_max_right 1 (1 - b)
  linarith [hmem, hdiv]

/-- Because $(-x^2) / x$ is unbounded below on $[1, \infty)$, Mathlib's totalized real infimum
evaluates to $0$. -/
theorem sInf_neg_sq_div_eq_zero : sInf ((fun x : ℝ ↦ (-x ^ 2) / x) '' Ici 1) = 0 :=
  Real.sInf_of_not_bddBelow not_bddBelow_neg_sq_div

/-- The continuous subadditive function $f(x) = -x^2$ on $[1, \infty)$ has no finite real limit
$\lim_{x \to \infty} f(x) / x$. -/
theorem not_tendsto_real_neg_sq_div :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ (-x ^ 2) / x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hcoe : Tendsto (fun x : ℝ ↦ (((-x ^ 2) / x : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
    EReal.tendsto_coe.mpr hL
  have heq : (L : EReal) = ⊥ := tendsto_nhds_unique hcoe tendsto_ereal_neg_sq_div_bot
  exact EReal.coe_ne_bot L heq

/-- Via a Hamel basis of $\mathbb{R} \mathbin{/} \mathrm{span}_{\mathbb{Q}}\{1\}$, there exists
a globally additive function $f : \mathbb{R} \to \mathbb{R}$ (hence subadditive on $[1, \infty)$)
such that $f(x) / x$ fails to converge even in $\overline{\mathbb{R}}$ as $x \to \infty$. -/
theorem exists_additive_subadditiveOnIci_no_ereal_limit :
    ∃ f : ℝ → ℝ, (∀ x y : ℝ, f (x + y) = f x + f y) ∧ SubadditiveOnIci f ∧
      ¬ ∃ L : EReal, Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop (𝓝 L) := by
  classical
  let K : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  let v : ℝ ⧸ K := K.mkQ (Real.sqrt 2)
  have hv : v ≠ 0 := by
    intro hv0
    have hmem : Real.sqrt 2 ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hv0
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    have hq' : (q : ℝ) = Real.sqrt 2 := by
      simpa [Rat.smul_def] using hq
    exact irrational_sqrt_two.ne_rat q hq'.symm
  let B := Module.Basis.ofVectorSpace ℚ (ℝ ⧸ K)
  have hex : ∃ j, B.coord j v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (B.forall_coord_eq_zero_iff.mp h)
  obtain ⟨j, hj⟩ := hex
  set c : ℚ := B.coord j v
  let g : ℝ →ₗ[ℚ] ℚ := ((-c⁻¹) • B.coord j).comp K.mkQ
  let f : ℝ → ℝ := fun x ↦ (g x : ℝ)
  have hf_add : ∀ x y : ℝ, f (x + y) = f x + f y := fun x y ↦ by
    dsimp [f]
    rw [map_add, Rat.cast_add]
  have hf_sub : SubadditiveOnIci f := fun x _ y _ ↦ by
    rw [hf_add x y]
  have hf_zero : f 0 = 0 := by
    dsimp [f]
    simp
  have hf_one : f 1 = 0 := by
    have h1 : (1 : ℝ) ∈ K := Submodule.mem_span_singleton_self 1
    have hmk : K.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero K).mpr h1
    dsimp [f, g]
    rw [show (Submodule.Quotient.mk (1 : ℝ) : ℝ ⧸ K) = K.mkQ 1 from rfl, hmk, map_zero,
      mul_zero, Rat.cast_zero]
  have hf_sqrt2 : f (Real.sqrt 2) = -1 := by
    dsimp [f, g]
    change ((-c⁻¹ * B.coord j v : ℚ) : ℝ) = -1
    have hmul : -c⁻¹ * c = -1 := by
      rw [neg_mul, inv_mul_cancel₀ hj]
    rw [show B.coord j v = c from rfl, hmul]
    norm_num
  have hf_nat : ∀ n : ℕ, f (n : ℝ) = 0 := by
    intro n
    induction n with
    | zero => simpa using hf_zero
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, hf_add, ih, hf_one, add_zero]
  have hf_nat_mul_sqrt2 : ∀ n : ℕ, f ((n : ℝ) * Real.sqrt 2) = -(n : ℝ) := by
    intro n
    induction n with
    | zero => simpa using hf_zero
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf_add, ih, hf_sqrt2]
      ring
  refine ⟨f, hf_add, hf_sub, ?_⟩
  rintro ⟨L, hL⟩
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have ha_tendsto : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ha_ratio :
      Tendsto (fun n : ℕ ↦ ((f (a n) / a n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
    have hconst :
        (fun n : ℕ ↦ ((f (a n) / a n : ℝ) : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext n
      dsimp [a]
      rw [hf_nat (n + 1), zero_div]
      rfl
    rw [hconst]
    exact tendsto_const_nhds
  have hL_zero : L = ((0 : ℝ) : EReal) :=
    tendsto_nhds_unique (hL.comp ha_tendsto) ha_ratio
  let b : ℕ → ℝ := fun n ↦ 1 + ((n + 1 : ℕ) : ℝ) * Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hb_tendsto : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (ha_tendsto.atTop_mul_const hsqrt_pos)
  have h_inv_nat : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha_tendsto
  have h_denom : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) + Real.sqrt 2)
      atTop (𝓝 (0 + Real.sqrt 2)) :=
    h_inv_nat.add tendsto_const_nhds
  have hb_real : Tendsto (fun n : ℕ ↦ f (b n) / b n) atTop (𝓝 (-1 / Real.sqrt 2)) := by
    have h_lim : Tendsto (fun n : ℕ ↦ (-1 : ℝ) / (1 / ((n + 1 : ℕ) : ℝ) + Real.sqrt 2))
        atTop (𝓝 ((-1 : ℝ) / (0 + Real.sqrt 2))) :=
      tendsto_const_nhds.div h_denom (by positivity)
    rw [zero_add] at h_lim
    refine h_lim.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb_pos : 0 < 1 + ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 := by positivity
    have hfb : f (b n) = -((n + 1 : ℕ) : ℝ) := by
      dsimp [b]
      rw [hf_add, hf_one, zero_add, hf_nat_mul_sqrt2]
    dsimp [b]
    rw [show f (1 + ((n + 1 : ℕ) : ℝ) * Real.sqrt 2) = f (b n) from rfl, hfb]
    field_simp [hn_pos.ne', hb_pos.ne']
  have hb_ereal : Tendsto (fun n : ℕ ↦ ((f (b n) / b n : ℝ) : EReal)) atTop
      (𝓝 ((-1 / Real.sqrt 2 : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hb_real
  have hL_neg : L = ((-1 / Real.sqrt 2 : ℝ) : EReal) :=
    tendsto_nhds_unique (hL.comp hb_tendsto) hb_ereal
  have hEq : ((-1 / Real.sqrt 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) :=
    hL_neg.symm.trans hL_zero
  have hReal : (-1 / Real.sqrt 2 : ℝ) = 0 := EReal.coe_eq_coe_iff.mp hEq
  exact (div_ne_zero (by norm_num) hsqrt_pos.ne') hReal

/-- Consequently, there exists an additive (hence subadditive on $[1, \infty)$) function
$f : \mathbb{R} \to \mathbb{R}$ for which $\lim_{x \to \infty} f(x) / x$ does not exist in
$\mathbb{R}$. -/
theorem exists_subadditiveOnIci_no_real_limit :
    ∃ f : ℝ → ℝ, (∀ x y : ℝ, f (x + y) = f x + f y) ∧ SubadditiveOnIci f ∧
      ¬ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / x) atTop (𝓝 L) := by
  obtain ⟨f, hf_add, hf_sub, hno⟩ := exists_additive_subadditiveOnIci_no_ereal_limit
  refine ⟨f, hf_add, hf_sub, ?_⟩
  rintro ⟨L, hL⟩
  exact hno ⟨(L : EReal), EReal.tendsto_coe.mpr hL⟩

/-- In particular, any subadditive function on $[1, \infty)$ whose normalized ratio has no
$\overline{\mathbb{R}}$ limit cannot be bounded above on $[1, 2]$. -/
theorem not_bddAbove_Icc_of_exists_no_ereal_limit :
    ∃ f : ℝ → ℝ, (∀ x y : ℝ, f (x + y) = f x + f y) ∧ SubadditiveOnIci f ∧
      ¬ BddAbove (f '' Icc 1 2) := by
  obtain ⟨f, hf_add, hf_sub, hno⟩ := exists_additive_subadditiveOnIci_no_ereal_limit
  exact ⟨f, hf_add, hf_sub, fun hbdd ↦ hno ⟨_, hille_tendsto_ereal_of_bddAbove hf_sub hbdd⟩⟩

end HilleErrata

/-! ### 2. Counterexamples for the constant-subsequence characterization of periodicity -/

section PeriodicErrata

/-- Converse counterexample for general infinite-subsequence partitions: the sequence
$u_1 = 0$, $u_{2m} = 0$, $u_{2m+1} = 1$ ($m \ge 1$) partitions $[1, \infty) \cap \mathbb{N}$
into $L = 2$ pairwise disjoint constant infinite subsequences with disjoint value ranges, yet is
not $2$-periodic ($u_3 = 1 \ne 0 = u_1$). -/
theorem nonperiodic_partition_counterexample :
    let u : ℕ → ℝ := fun n ↦ if n = 1 ∨ n % 2 = 0 then 0 else 1
    (∃ (φ : Fin 2 → ℕ → ℕ) (c : Fin 2 → ℝ),
      (∀ i : Fin 2, StrictMono (φ i) ∧ ∀ k : ℕ, 1 ≤ φ i k) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) ∧
      (⋃ i : Fin 2, Set.range (φ i)) = Ici 1 ∧
      (∀ (i : Fin 2) (k : ℕ), u (φ i k) = c i) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (fun k ↦ u (φ i k)))
        (Set.range (fun k ↦ u (φ j k))))) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → u (n + 2) = u n) := by
  intro u
  let φ0 : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 2 * k
  let φ1 : ℕ → ℕ := fun k ↦ 2 * k + 3
  let φ : Fin 2 → ℕ → ℕ := fun i k ↦ if i = 0 then φ0 k else φ1 k
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hmono : ∀ i : Fin 2, StrictMono (φ i) ∧ ∀ k : ℕ, 1 ≤ φ i k := by
    intro i
    rcases hfin2 i with rfl | rfl
    · refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
      · dsimp [φ, φ0]
        split_ifs <;> omega
      · dsimp [φ, φ0]
        split_ifs <;> omega
    · refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
      · dsimp [φ, φ1]
        omega
      · dsimp [φ, φ1]
        omega
  have hdisj_idx : ∀ i j : Fin 2, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro n ⟨k, rfl⟩ ⟨m, hm⟩
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact hij rfl
    · dsimp [φ, φ0, φ1] at hm
      split_ifs at hm <;> omega
    · dsimp [φ, φ0, φ1] at hm
      split_ifs at hm <;> omega
    · exact hij rfl
  have hunion : (⋃ i : Fin 2, Set.range (φ i)) = Ici 1 := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_Ici]
    constructor
    · rintro ⟨i, k, rfl⟩
      exact (hmono i).2 k
    · intro hn
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · exact ⟨0, 0, rfl⟩
      · by_cases hev : n % 2 = 0
        · refine ⟨0, n / 2, ?_⟩
          dsimp [φ, φ0]
          split_ifs <;> omega
        · refine ⟨1, (n - 3) / 2, ?_⟩
          dsimp [φ, φ1]
          omega
  have hconst : ∀ (i : Fin 2) (k : ℕ), u (φ i k) = c i := by
    intro i k
    rcases hfin2 i with rfl | rfl
    · dsimp [φ, φ0, c, u]
      split_ifs <;> first | rfl | omega
    · dsimp [φ, φ1, c, u]
      split_ifs <;> first | rfl | omega
  have hdisj_val :
      Pairwise (fun i j ↦ Disjoint (Set.range (fun k ↦ u (φ i k)))
        (Set.range (fun k ↦ u (φ j k)))) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨m, rfl⟩ ⟨n, hn⟩
    dsimp only at hn
    rw [hconst i m, hconst j n] at hn
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact hij rfl
    · norm_num [c] at hn
    · norm_num [c] at hn
    · exact hij rfl
  have hnot2 : ¬ (∀ n : ℕ, 1 ≤ n → u (n + 2) = u n) := by
    intro h
    have h1 := h 1 le_rfl
    norm_num [u] at h1
  exact ⟨⟨φ, c, hmono, hdisj_idx, hunion, hconst, hdisj_val⟩, hnot2⟩

/-- In fact, the counterexample sequence $u_1 = 0$, $u_{2m} = 0$, $u_{2m+1} = 1$ ($m \ge 1$)
is not positive-index periodic for any period $L > 0$. -/
theorem nonperiodic_partition_not_periodic_any_period :
    let u : ℕ → ℝ := fun n ↦ if n = 1 ∨ n % 2 = 0 then 0 else 1
    ∀ L : ℕ, 0 < L → ¬ (∀ n : ℕ, 1 ≤ n → u (n + L) = u n) := by
  intro u L hL hper
  by_cases hev : L % 2 = 0
  · have h1 := hper 1 le_rfl
    have hu1 : u 1 = 0 := by simp [u]
    have huL : u (1 + L) = 1 := by dsimp [u]; split_ifs <;> first | omega | rfl
    rw [hu1, huL] at h1
    norm_num at h1
  · have h2 := hper 2 (by norm_num)
    have hu2 : u 2 = 0 := by simp [u]
    have huL : u (2 + L) = 1 := by dsimp [u]; split_ifs <;> first | omega | rfl
    rw [hu2, huL] at h2
    norm_num at h2

/-- Under strict Euclidean round-robin extraction $v^i_k = u_{i + 1 + k \ell}$, a $3$-periodic
sequence with repeated values inside its period—here $u = (1, 1, 0, 1, 1, 0, \dots)$—cannot be
represented by $\ell < 3$ constant round-robin subsequences. -/
theorem periodic_three_no_interleaved_two_counterexample :
    let u : ℕ → ℝ := fun n ↦ if n % 3 = 0 then 0 else 1
    (∀ n : ℕ, 1 ≤ n → u (n + 3) = u n) ∧
    ¬ ∃ (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ),
      ℓ < 3 ∧ 0 < ℓ ∧
      (∀ i : Fin ℓ, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧
      (∀ (i : Fin ℓ) (k : ℕ), u (i.1 + 1 + k * ℓ) = v i k) := by
  intro u
  refine ⟨fun n _ ↦ by simp [u], ?_⟩
  rintro ⟨ℓ, v, hℓ3, hℓ0, hconst, hinter⟩
  let i0 : Fin ℓ := ⟨0, hℓ0⟩
  obtain ⟨c, hc⟩ := hconst i0
  have hv0 : v i0 0 = 1 := by
    rw [← hinter i0 0]
    norm_num [i0, u]
  have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl
  · have hv2 : v i0 2 = 0 := by
      rw [← hinter i0 2]
      norm_num [i0, u]
    have h01 : (0 : ℝ) = 1 := by
      calc (0 : ℝ) = v i0 2 := hv2.symm
        _ = c := hc 2
        _ = v i0 0 := (hc 0).symm
        _ = 1 := hv0
    norm_num at h01
  · have hv1 : v i0 1 = 0 := by
      rw [← hinter i0 1]
      norm_num [i0, u]
    have h01 : (0 : ℝ) = 1 := by
      calc (0 : ℝ) = v i0 1 := hv1.symm
        _ = c := hc 1
        _ = v i0 0 := (hc 0).symm
        _ = 1 := hv0
    norm_num at h01

/-- Moreover, $u = (1, 1, 0, 1, 1, 0, \dots)$ admits no pairwise value-disjoint constant
round-robin representation for any $1 \le \ell \le 3$. -/
theorem periodic_three_no_disjoint_interleaved_le_three :
    let u : ℕ → ℝ := fun n ↦ if n % 3 = 0 then 0 else 1
    ¬ ∃ (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ),
      ℓ ≤ 3 ∧ 0 < ℓ ∧
      (∀ i : Fin ℓ, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (v i)) (Set.range (v j))) ∧
      (∀ (i : Fin ℓ) (k : ℕ), u (i.1 + 1 + k * ℓ) = v i k) := by
  intro u
  rintro ⟨ℓ, v, hℓ3, hℓ0, hconst, hdisj, hinter⟩
  rcases Nat.lt_or_eq_of_le hℓ3 with hlt | rfl
  · exact periodic_three_no_interleaved_two_counterexample.2 ⟨ℓ, v, hlt, hℓ0, hconst, hinter⟩
  · have hneq := hdisj (by decide : (0 : Fin 3) ≠ 1)
    dsimp only at hneq
    rw [Set.disjoint_left] at hneq
    have hv0 : (1 : ℝ) ∈ Set.range (v 0) := ⟨0, by rw [← hinter 0 0]; norm_num [u]⟩
    have hv1 : (1 : ℝ) ∈ Set.range (v 1) := ⟨0, by rw [← hinter 1 0]; norm_num [u]⟩
    exact hneq hv0 hv1

/-- Even the constant sequence $u_n = 1$ (which has period $2$) fails pairwise value-disjointness
for its $2$ Euclidean round-robin subsequences. -/
theorem const_one_two_interleaved_not_disjoint :
    let u : ℕ → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℕ → ℝ := fun i k ↦ u (i.1 + 1 + k * 2)
    (∀ n : ℕ, 1 ≤ n → u (n + 2) = u n) ∧
    (∀ i : Fin 2, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧
    (∀ (i : Fin 2) (k : ℕ), u (i.1 + 1 + k * 2) = v i k) ∧
    ¬ Disjoint (Set.range (v 0)) (Set.range (v 1)) := by
  intro u v
  refine ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨1, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, ?_⟩
  rw [Set.disjoint_left]
  intro h
  exact h ⟨0, rfl⟩ ⟨0, rfl⟩

end PeriodicErrata

end Papers.arxiv_2410_21437
