module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirabel Hu, Daniel Sleator, and William
   Tsin, "Wythoff's Nim with Finite Alterations", arXiv:2408.02851,
   https://arxiv.org/abs/2408.02851. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Equality and Offset Uniqueness for Altered Wythoff's Nim

This module formalizes the asymptotic equality relation on subsets of $\mathbb{Z}^2$,
sublinear-boundary translation invariance, and offset uniqueness relative to natural
Wythoff's Nim from Section 5 of Mirabel Hu, Daniel Sleator, and William Tsin,
*Wythoff's Nim with Finite Alterations* (`arXiv:2408.02851`,
`offset.tex`).

## Main declarations

* `WythoffNim.offsetSet`, `latticeBall`, `ballCount`, `AsymptoticallyEqual`: translation
  $S_{(\Delta x, \Delta y)}$, integer disk $B_n = \{(x, y) \mid x^2 + y^2 \le n^2\}$,
  counting function $|S \cap B_n|$, and asymptotic equality
  $\lim_{n \to \infty} |(S \cap T) \cap B_n| / |(S \cup T) \cap B_n| = 1$, equivalence
  (`asymptoticallyEqual_refl`, `asymptoticallyEqual_symm`, `asymptoticallyEqual_trans`), and
  symmetric-difference characterizations.
* `WythoffNim.HasSublinearBoundary`: sets with $\lim_{n \to \infty} |S \cap B_{n+r}| /
  |S \cap B_n| = 1$ for all $r \in \mathbb{N}$, preserved under offset and asymptotic equality.
* `WythoffNim.upperBeamInt`, `lowerBeamInt`, `wythoffIntSet`: natural Wythoff Beatty beams,
  linear growth bounds ($\sqrt{\varphi^2 + \varphi^4}$), `hasSublinearBoundary_wythoffIntSet`,
  `eq_zero_of_asymptoticallyEqual_offsetSet_wythoffIntSet`, and
  `unique_offset_of_asymptoticallyEqual_wythoffIntSet`.

## Source correspondence

* `offset.tex` (lines 7--31): `offsetSet`, `latticeBall`,
  `ballCount`, `AsymptoticallyEqual`, `asymptoticallyEqual_refl`, `asymptoticallyEqual_symm`,
  `asymptoticallyEqual_trans`, `asymptoticallyEqual_iff_tendsto_symmDiff`,
  `asymptoticallyEqual_of_tendsto_symmDiff_div_left`,
  `asymptoticallyEqual_of_tendsto_symmDiff_div_right`.
* `offset.tex` (lines 83--118, `\label{theorem:unique-offset}`
  uniqueness half): `HasSublinearBoundary`, `HasSublinearBoundary.offsetSet`,
  `HasSublinearBoundary.asymptoticallyEqual_offsetSet`,
  `HasSublinearBoundary.of_asymptoticallyEqual`, `upperBeamInt`, `lowerBeamInt`, `wythoffIntSet`,
  `hasSublinearBoundary_wythoffIntSet`, `eq_zero_of_asymptoticallyEqual_offsetSet_wythoffIntSet`,
  `unique_offset_of_asymptoticallyEqual_wythoffIntSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace WythoffNim

open Filter

/-! ## Offsets, lattice balls, and asymptotic equality -/

section OffsetsAndBalls

/-- Translation $S_{(\Delta x, \Delta y)} = \{(x + \Delta x, y + \Delta y) \mid (x, y) \in S\}$
of $S \subseteq \mathbb{Z}^2$ by $\delta = (\Delta x, \Delta y)$. -/
def offsetSet (S : Set (ℤ × ℤ)) (δ : ℤ × ℤ) : Set (ℤ × ℤ) :=
  (fun p ↦ (p.1 + δ.1, p.2 + δ.2)) '' S

/-- Definitional unfolding of `WythoffNim.offsetSet`. -/
theorem offsetSet_def (S : Set (ℤ × ℤ)) (δ : ℤ × ℤ) :
    offsetSet S δ = (fun p ↦ (p.1 + δ.1, p.2 + δ.2)) '' S := rfl

/-- Membership characterization for `offsetSet`. -/
@[simp, grind =]
theorem mem_offsetSet_iff {S : Set (ℤ × ℤ)} {δ q : ℤ × ℤ} :
    q ∈ offsetSet S δ ↔ (q.1 - δ.1, q.2 - δ.2) ∈ S :=
  ⟨fun ⟨_, hp, hq⟩ ↦ hq ▸ by simpa using hp, fun hq ↦ ⟨(_, _), hq, by ext <;> simp⟩⟩

/-- Translating a set by $(0, 0)$ leaves it unchanged. -/
@[simp, grind =]
theorem offsetSet_zero (S : Set (ℤ × ℤ)) : offsetSet S (0, 0) = S := by ext q; simp

/-- Iterated translation adds the offset vectors. -/
@[simp, grind =]
theorem offsetSet_offsetSet (S : Set (ℤ × ℤ)) (δ₁ δ₂ : ℤ × ℤ) :
    offsetSet (offsetSet S δ₁) δ₂ = offsetSet S (δ₁.1 + δ₂.1, δ₁.2 + δ₂.2) := by
  ext q; simp [sub_sub, add_comm]

/-- Translation distributes over set intersection. -/
@[simp, grind =]
theorem offsetSet_inter (S T : Set (ℤ × ℤ)) (δ : ℤ × ℤ) :
    offsetSet (S ∩ T) δ = offsetSet S δ ∩ offsetSet T δ := by ext q; simp

/-- Translation distributes over set union. -/
@[simp, grind =]
theorem offsetSet_union (S T : Set (ℤ × ℤ)) (δ : ℤ × ℤ) :
    offsetSet (S ∪ T) δ = offsetSet S δ ∪ offsetSet T δ := by ext q; simp

/-- Translation distributes over set difference. -/
@[simp, grind =]
theorem offsetSet_diff (S T : Set (ℤ × ℤ)) (δ : ℤ × ℤ) :
    offsetSet (S \ T) δ = offsetSet S δ \ offsetSet T δ := by ext q; simp

/-- Translation distributes over symmetric difference. -/
@[simp, grind =]
theorem offsetSet_symmDiff (S T : Set (ℤ × ℤ)) (δ : ℤ × ℤ) :
    offsetSet (symmDiff S T) δ = symmDiff (offsetSet S δ) (offsetSet T δ) := by
  ext q; simp [Set.mem_symmDiff]

/-- Translation preserves nonemptiness. -/
@[simp, grind =]
theorem offsetSet_nonempty_iff {S : Set (ℤ × ℤ)} {δ : ℤ × ℤ} :
    (offsetSet S δ).Nonempty ↔ S.Nonempty := by simp [offsetSet_def]

/-- The lattice ball $B_n = \{(x, y) \in \mathbb{Z}^2 \mid x^2 + y^2 \le n^2\}$ of radius $n$. -/
def latticeBall (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ) ^ 2)

/-- Definitional unfolding of `WythoffNim.latticeBall`. -/
theorem latticeBall_def (n : ℕ) :
    latticeBall n = (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      (fun p ↦ p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ) ^ 2) := rfl

/-- Membership characterization for `latticeBall`. -/
@[simp, grind =]
theorem mem_latticeBall_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ latticeBall n ↔ p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ) ^ 2 := by
  rw [latticeBall_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩ <;>
    exact ⟨by nlinarith [sq_nonneg p.1, sq_nonneg p.2], by nlinarith [sq_nonneg p.1, sq_nonneg p.2]⟩

/-- Monotonicity of `latticeBall` in the radius $n$. -/
theorem latticeBall_mono {m n : ℕ} (h : m ≤ n) : latticeBall m ⊆ latticeBall n := fun _ hp ↦ by
  rw [mem_latticeBall_iff] at hp ⊢; have hm : (m : ℤ) ≤ n := by exact_mod_cast h
  nlinarith

private lemma mul_le_of_sq_le {x y : ℤ} {n : ℕ} (hx : x ^ 2 ≤ (n : ℤ) ^ 2) :
    x * y ≤ (n : ℤ) * |y| :=
  (le_abs_self (x * y)).trans ((abs_mul x y).symm ▸
    mul_le_mul_of_nonneg_right (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_nonneg y))

/-- Translating a point in $B_n$ by $(dx, dy)$ lands in $B_{n + |dx| + |dy|}$. -/
theorem add_mem_latticeBall {n : ℕ} {p : ℤ × ℤ} (dx dy : ℤ) (hp : p ∈ latticeBall n) :
    (p.1 + dx, p.2 + dy) ∈ latticeBall (n + dx.natAbs + dy.natAbs) := by
  rw [mem_latticeBall_iff] at hp ⊢
  have hax : p.1 * dx ≤ (n : ℤ) * |dx| := mul_le_of_sq_le (by nlinarith [sq_nonneg p.2])
  have hay : p.2 * dy ≤ (n : ℤ) * |dy| := mul_le_of_sq_le (by nlinarith [sq_nonneg p.1])
  rw [Nat.cast_add, Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
  nlinarith [sq_abs dx, sq_abs dy, mul_nonneg (abs_nonneg dx) (abs_nonneg dy)]

/-- The number $|S \cap B_n|$ of lattice points of $S$ inside $B_n$. -/
noncomputable def ballCount (S : Set (ℤ × ℤ)) (n : ℕ) : ℕ := by
  classical exact ((latticeBall n).filter (· ∈ S)).card

/-- Equality between `ballCount` and the filtered cardinality for any decidable predicate. -/
theorem ballCount_eq_card (S : Set (ℤ × ℤ)) (n : ℕ) [DecidablePred (· ∈ S)] :
    ballCount S n = ((latticeBall n).filter (· ∈ S)).card := by rw [ballCount]; congr! 2

/-- Monotonicity of `ballCount` under set inclusion. -/
theorem ballCount_mono {S T : Set (ℤ × ℤ)} (h : S ⊆ T) (n : ℕ) :
    ballCount S n ≤ ballCount T n := by
  classical
  rw [ballCount_eq_card, ballCount_eq_card]
  exact Finset.card_le_card fun _ hp ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, h (Finset.mem_filter.1 hp).2⟩

/-- Monotonicity of `ballCount` in the ball radius $n$. -/
theorem ballCount_le_ballCount_of_le {S : Set (ℤ × ℤ)} {m n : ℕ} (h : m ≤ n) :
    ballCount S m ≤ ballCount S n := by
  classical
  rw [ballCount_eq_card, ballCount_eq_card]
  exact Finset.card_le_card fun _ hp ↦
    Finset.mem_filter.2 ⟨latticeBall_mono h (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩

/-- The intersection count inside $B_n$ is bounded by the union count inside $B_n$. -/
theorem ballCount_inter_le_union (S T : Set (ℤ × ℤ)) (n : ℕ) :
    ballCount (S ∩ T) n ≤ ballCount (S ∪ T) n :=
  ballCount_mono (Set.inter_subset_left.trans Set.subset_union_left) n

/-- Inclusion-exclusion identity for `ballCount` of a union and intersection. -/
theorem ballCount_union_add_inter (S T : Set (ℤ × ℤ)) (n : ℕ) :
    ballCount (S ∪ T) n + ballCount (S ∩ T) n = ballCount S n + ballCount T n := by
  classical
  simp only [ballCount_eq_card, Set.mem_union, Set.mem_inter_iff, Finset.filter_or,
    Finset.filter_and]
  exact Finset.card_union_add_card_inter _ _

/-- Partition identity for symmetric difference and intersection counts inside $B_n$. -/
theorem ballCount_symmDiff_add_inter (S T : Set (ℤ × ℤ)) (n : ℕ) :
    ballCount (symmDiff S T) n + ballCount (S ∩ T) n = ballCount (S ∪ T) n := by
  classical
  simp only [ballCount_eq_card]
  rw [show (latticeBall n).filter (· ∈ S ∪ T) = (latticeBall n).filter (· ∈ symmDiff S T) ∪
      (latticeBall n).filter (· ∈ S ∩ T) from Finset.ext fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union, Set.mem_symmDiff,
      Set.mem_inter_iff]; tauto,
    Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff] at h1 h2; tauto)]

/-- The ball count of the empty set is $0$. -/
@[simp, grind =]
theorem ballCount_empty (n : ℕ) : ballCount ∅ n = 0 := by
  classical
  simp [ballCount_eq_card]

/-- A finite subset of $\mathbb{Z}^2$ has uniformly bounded ball counts. -/
theorem ballCount_le_of_finite {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    ∃ C : ℕ, ∀ n : ℕ, ballCount S n ≤ C := by
  classical
  refine ⟨hS.toFinset.card, fun n ↦ ?_⟩
  rw [ballCount_eq_card]
  exact Finset.card_le_card fun p hp ↦ hS.mem_toFinset.2 (Finset.mem_filter.1 hp).2

/-- Upper bound on the ball count of a translated set via radius enlargement. -/
theorem ballCount_offsetSet_le (S : Set (ℤ × ℤ)) (δ : ℤ × ℤ) (n : ℕ) :
    ballCount (offsetSet S δ) n ≤ ballCount S (n + δ.1.natAbs + δ.2.natAbs) := by
  classical
  rw [ballCount_eq_card, ballCount_eq_card]
  refine Finset.card_le_card_of_injOn (fun q ↦ (q.1 - δ.1, q.2 - δ.2)) ?_ ?_
  · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, mem_offsetSet_iff] at hq ⊢
    have hball := add_mem_latticeBall (-δ.1) (-δ.2) hq.1
    simp only [Int.natAbs_neg, ← sub_eq_add_neg] at hball; exact ⟨hball, hq.2⟩
  · intro q₁ _ q₂ _ h; ext <;> simp_all [Prod.ext_iff]

/-- Lower bound on the ball count of a translated set via radius enlargement. -/
theorem le_ballCount_offsetSet (S : Set (ℤ × ℤ)) (δ : ℤ × ℤ) (n : ℕ) :
    ballCount S n ≤ ballCount (offsetSet S δ) (n + δ.1.natAbs + δ.2.natAbs) := by
  simpa [Int.natAbs_neg, offsetSet_offsetSet] using
    ballCount_offsetSet_le (offsetSet S δ) (-δ.1, -δ.2) n

private lemma eventually_pos_ballCount {S : Set (ℤ × ℤ)} (hS : S.Nonempty) :
    ∀ᶠ n in atTop, 0 < ballCount S n := by
  classical
  obtain ⟨p, hp⟩ := hS; rw [eventually_atTop]
  refine ⟨p.1.natAbs + p.2.natAbs, fun n hn ↦ ?_⟩
  rw [ballCount_eq_card, Finset.card_pos]
  refine ⟨p, Finset.mem_filter.2 ⟨mem_latticeBall_iff.2 ?_, hp⟩⟩
  nlinarith [Int.natAbs_sq p.1, Int.natAbs_sq p.2, Int.natCast_nonneg p.1.natAbs,
    Int.natCast_nonneg p.2.natAbs, (by exact_mod_cast hn : (p.1.natAbs : ℤ) + p.2.natAbs ≤ n)]

private lemma nonempty_of_ballCount_pos {S : Set (ℤ × ℤ)} {n : ℕ} (h : 0 < ballCount S n) :
    S.Nonempty := by
  classical
  rw [ballCount_eq_card, Finset.card_pos] at h
  obtain ⟨p, hp⟩ := h; exact ⟨p, (Finset.mem_filter.1 hp).2⟩

private lemma pos_of_cast_div_pos {a b : ℕ} (h : (0 : ℝ) < (a : ℝ) / (b : ℝ)) : 0 < a := by
  by_contra h0; simp [show a = 0 by omega] at h

/-- Asymptotic equality: $\lim_{n \to \infty} |(S \cap T) \cap B_n| / |(S \cup T) \cap B_n| = 1$. -/
def AsymptoticallyEqual (S T : Set (ℤ × ℤ)) : Prop :=
  Tendsto (fun n : ℕ ↦ (ballCount (S ∩ T) n : ℝ) / (ballCount (S ∪ T) n : ℝ)) atTop (nhds 1)

/-- Definitional unfolding of `WythoffNim.AsymptoticallyEqual`. -/
theorem asymptoticallyEqual_def (S T : Set (ℤ × ℤ)) :
    AsymptoticallyEqual S T ↔
      Tendsto (fun n : ℕ ↦ (ballCount (S ∩ T) n : ℝ) / (ballCount (S ∪ T) n : ℝ))
        atTop (nhds 1) := Iff.rfl

end OffsetsAndBalls

/-! ## Equivalence relation and symmetric-difference characterizations -/

section EquivalenceAndChar

/-- Every nonempty subset of $\mathbb{Z}^2$ is asymptotically equal to itself. -/
theorem asymptoticallyEqual_refl {S : Set (ℤ × ℤ)} (hS : S.Nonempty) :
    AsymptoticallyEqual S S := by
  rw [asymptoticallyEqual_def]; refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_pos_ballCount hS] with n hn
  rw [Set.inter_self, Set.union_self, div_self (Nat.cast_ne_zero.2 hn.ne')]

/-- Symmetry of `AsymptoticallyEqual`. -/
theorem asymptoticallyEqual_symm {S T : Set (ℤ × ℤ)} (h : AsymptoticallyEqual S T) :
    AsymptoticallyEqual T S := by
  simpa [AsymptoticallyEqual, Set.inter_comm, Set.union_comm] using h

/-- Characterization of asymptotic equality via vanishing symmetric-difference density on
$S \cup T$, assuming $S \cup T$ is nonempty. -/
theorem asymptoticallyEqual_iff_tendsto_symmDiff {S T : Set (ℤ × ℤ)} (hST : (S ∪ T).Nonempty) :
    AsymptoticallyEqual S T ↔
      Tendsto (fun n ↦ (ballCount (symmDiff S T) n : ℝ) / (ballCount (S ∪ T) n : ℝ))
        atTop (nhds 0) := by
  have hev : ∀ᶠ n in atTop, (ballCount (symmDiff S T) n : ℝ) / (ballCount (S ∪ T) n : ℝ) =
      1 - (ballCount (S ∩ T) n : ℝ) / (ballCount (S ∪ T) n : ℝ) := by
    filter_upwards [eventually_pos_ballCount hST] with n hn
    have hsum : (ballCount (symmDiff S T) n : ℝ) + (ballCount (S ∩ T) n : ℝ) =
        (ballCount (S ∪ T) n : ℝ) := by exact_mod_cast ballCount_symmDiff_add_inter S T n
    field_simp [Nat.cast_ne_zero.2 hn.ne']; linarith
  constructor
  · intro h; simpa [sub_self] using (tendsto_const_nhds.sub h).congr' (hev.mono fun _ h ↦ h.symm)
  · intro h; rw [asymptoticallyEqual_def]
    simpa [sub_zero] using (tendsto_const_nhds.sub h).congr' (hev.mono fun _ hn ↦ by linarith)

private lemma AsymptoticallyEqual.inter_nonempty {S T : Set (ℤ × ℤ)}
    (h : AsymptoticallyEqual S T) : (S ∩ T).Nonempty := by
  obtain ⟨_, hn⟩ := (h.eventually (Ioi_mem_nhds zero_lt_one)).exists
  exact nonempty_of_ballCount_pos (pos_of_cast_div_pos hn)

private lemma AsymptoticallyEqual.union_nonempty {S T : Set (ℤ × ℤ)}
    (h : AsymptoticallyEqual S T) : (S ∪ T).Nonempty :=
  h.inter_nonempty.mono (Set.inter_subset_left.trans Set.subset_union_left)

private lemma tendsto_div_of_div_denom {f g h : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (fun n ↦ f n / h n) atTop (nhds a))
    (hg : Tendsto (fun n ↦ g n / h n) atTop (nhds 1)) (hh : ∀ᶠ n in atTop, h n ≠ 0) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds a) := by
  simpa [div_one] using (hf.div hg one_ne_zero).congr'
    (hh.mono fun n hn ↦ div_div_div_cancel_right₀ hn (f n) (g n))

private lemma AsymptoticallyEqual.tendsto_div_union_left {S T : Set (ℤ × ℤ)}
    (h : AsymptoticallyEqual S T) :
    Tendsto (fun n : ℕ ↦ (ballCount S n : ℝ) / (ballCount (S ∪ T) n : ℝ)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast ballCount_mono Set.inter_subset_left n) (Nat.cast_nonneg _)
  · filter_upwards [eventually_pos_ballCount h.union_nonempty] with n hn
    exact (div_le_one (Nat.cast_pos.2 hn)).2
      (by exact_mod_cast ballCount_mono Set.subset_union_left n)

private lemma AsymptoticallyEqual.tendsto_ballCount_div {S T : Set (ℤ × ℤ)}
    (h : AsymptoticallyEqual S T) :
    Tendsto (fun n : ℕ ↦ (ballCount T n : ℝ) / (ballCount S n : ℝ)) atTop (nhds 1) := by
  have hR : Tendsto (fun n ↦ (ballCount T n : ℝ) / (ballCount (S ∪ T) n : ℝ)) atTop (nhds 1) := by
    simpa [Set.union_comm] using (asymptoticallyEqual_symm h).tendsto_div_union_left
  exact tendsto_div_of_div_denom hR h.tendsto_div_union_left
    ((eventually_pos_ballCount h.union_nonempty).mono fun _ hn ↦ Nat.cast_ne_zero.2 hn.ne')

private lemma AsymptoticallyEqual.tendsto_symmDiff_div_left {S T : Set (ℤ × ℤ)}
    (h : AsymptoticallyEqual S T) :
    Tendsto (fun n : ℕ ↦ (ballCount (symmDiff S T) n : ℝ) / (ballCount S n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_of_div_denom ((asymptoticallyEqual_iff_tendsto_symmDiff h.union_nonempty).1 h)
    h.tendsto_div_union_left
    ((eventually_pos_ballCount h.union_nonempty).mono fun _ hn ↦ Nat.cast_ne_zero.2 hn.ne')

/-- If $S$ is nonempty and $|(S \mathbin{\triangle} T) \cap B_n| / |S \cap B_n| \to 0$, then
$S$ and $T$ are asymptotically equal. -/
theorem asymptoticallyEqual_of_tendsto_symmDiff_div_left {S T : Set (ℤ × ℤ)} (hS : S.Nonempty)
    (h : Tendsto (fun n ↦ (ballCount (symmDiff S T) n : ℝ) / (ballCount S n : ℝ))
      atTop (nhds 0)) : AsymptoticallyEqual S T := by
  rw [asymptoticallyEqual_iff_tendsto_symmDiff (hS.mono Set.subset_union_left)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (by filter_upwards with n; positivity) ?_
  filter_upwards [eventually_pos_ballCount hS] with n hn
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 hn)
    (by exact_mod_cast ballCount_mono Set.subset_union_left n)

/-- If $T$ is nonempty and $|(S \mathbin{\triangle} T) \cap B_n| / |T \cap B_n| \to 0$, then
$S$ and $T$ are asymptotically equal. -/
theorem asymptoticallyEqual_of_tendsto_symmDiff_div_right {S T : Set (ℤ × ℤ)} (hT : T.Nonempty)
    (h : Tendsto (fun n ↦ (ballCount (symmDiff S T) n : ℝ) / (ballCount T n : ℝ))
      atTop (nhds 0)) : AsymptoticallyEqual S T :=
  asymptoticallyEqual_symm
    (asymptoticallyEqual_of_tendsto_symmDiff_div_left hT (by simpa [symmDiff_comm] using h))

/-- Transitivity of `AsymptoticallyEqual`. -/
theorem asymptoticallyEqual_trans {S T U : Set (ℤ × ℤ)}
    (hST : AsymptoticallyEqual S T) (hTU : AsymptoticallyEqual T U) :
    AsymptoticallyEqual S U := by
  have hS := hST.inter_nonempty.mono Set.inter_subset_left
  have hT := hST.inter_nonempty.mono Set.inter_subset_right
  have hSTd : Tendsto (fun n ↦ (ballCount (symmDiff S T) n : ℝ) / (ballCount T n : ℝ))
      atTop (nhds 0) := by
    simpa [symmDiff_comm] using (asymptoticallyEqual_symm hST).tendsto_symmDiff_div_left
  have hSUdT : Tendsto (fun n ↦ (ballCount (symmDiff S U) n : ℝ) / (ballCount T n : ℝ))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hSTd.add hTU.tendsto_symmDiff_div_left)
      (by filter_upwards with n; positivity) ?_
    filter_upwards with n
    have hsub : symmDiff S U ⊆ symmDiff S T ∪ symmDiff T U := fun _ hp ↦ by
      simp only [Set.mem_union, Set.mem_symmDiff] at hp ⊢; tauto
    have hle2 := ballCount_union_add_inter (symmDiff S T) (symmDiff T U) n
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (ballCount_mono hsub n).trans (by omega)) (Nat.cast_nonneg _)
  exact asymptoticallyEqual_of_tendsto_symmDiff_div_left hS
    (tendsto_div_of_div_denom hSUdT (asymptoticallyEqual_symm hST).tendsto_ballCount_div
      ((eventually_pos_ballCount hT).mono fun _ hn ↦ Nat.cast_ne_zero.2 hn.ne'))

end EquivalenceAndChar

/-! ## Sublinear boundary and translation invariance -/

section SublinearBoundary

/-- Sublinear boundary: $\lim_{n \to \infty} |S \cap B_{n+r}| / |S \cap B_n| = 1$ for all $r$. -/
def HasSublinearBoundary (S : Set (ℤ × ℤ)) : Prop :=
  ∀ r : ℕ, Tendsto (fun n : ℕ ↦ (ballCount S (n + r) : ℝ) / (ballCount S n : ℝ)) atTop (nhds 1)

/-- Definitional unfolding of `WythoffNim.HasSublinearBoundary`. -/
theorem hasSublinearBoundary_def (S : Set (ℤ × ℤ)) :
    HasSublinearBoundary S ↔
      ∀ r : ℕ, Tendsto (fun n : ℕ ↦ (ballCount S (n + r) : ℝ) / (ballCount S n : ℝ))
        atTop (nhds 1) := Iff.rfl

/-- Any set with sublinear boundary is nonempty. -/
theorem HasSublinearBoundary.nonempty {S : Set (ℤ × ℤ)} (hS : HasSublinearBoundary S) :
    S.Nonempty := by
  obtain ⟨_, hn⟩ := ((hS 0).eventually (Ioi_mem_nhds zero_lt_one)).exists
  exact nonempty_of_ballCount_pos (pos_of_cast_div_pos hn)

private lemma tendsto_sub_nat_atTop (d : ℕ) : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b + d, fun _ hn ↦ by omega⟩

private lemma ballCount_sub_le_offsetSet (S : Set (ℤ × ℤ)) (δ : ℤ × ℤ) {n : ℕ}
    (hn : δ.1.natAbs + δ.2.natAbs ≤ n) :
    ballCount S (n - (δ.1.natAbs + δ.2.natAbs)) ≤ ballCount (offsetSet S δ) n := by
  have h := le_ballCount_offsetSet S δ (n - (δ.1.natAbs + δ.2.natAbs))
  rwa [show n - (δ.1.natAbs + δ.2.natAbs) + δ.1.natAbs + δ.2.natAbs = n by omega] at h

/-- The sublinear-boundary property is preserved under translation. -/
theorem HasSublinearBoundary.offsetSet {S : Set (ℤ × ℤ)} (hS : HasSublinearBoundary S)
    (δ : ℤ × ℤ) : HasSublinearBoundary (WythoffNim.offsetSet S δ) := by
  intro r; set d : ℕ := δ.1.natAbs + δ.2.natAbs; have hS_ne := hS.nonempty
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hS (r + 2 * d)).comp (tendsto_sub_nat_atTop d)) ?_ ?_
  · filter_upwards [eventually_pos_ballCount (offsetSet_nonempty_iff.2 hS_ne)] with n hn
    exact (one_le_div (Nat.cast_pos.2 hn)).2
      (by exact_mod_cast ballCount_le_ballCount_of_le (Nat.le_add_right n r))
  · filter_upwards [eventually_ge_atTop d,
        (tendsto_sub_nat_atTop d).eventually (eventually_pos_ballCount hS_ne)] with n hnd hpos_nat
    have h1 : ballCount (WythoffNim.offsetSet S δ) (n + r) ≤ ballCount S (n + r + d) := by
      simpa [d, add_assoc] using ballCount_offsetSet_le S δ (n + r)
    have h2 := ballCount_sub_le_offsetSet S δ hnd
    have hpos1 : (0 : ℝ) < (ballCount S (n - d) : ℝ) := Nat.cast_pos.2 hpos_nat
    have hpos2 : (0 : ℝ) < (ballCount (WythoffNim.offsetSet S δ) n : ℝ) :=
      hpos1.trans_le (by exact_mod_cast h2)
    rw [Function.comp_apply, show n - d + (r + 2 * d) = n + r + d by omega]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos2.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 (by exact_mod_cast h2))

/-- If $S$ has sublinear boundary and $S \sim T$, then $S_\delta \sim T_\delta$. -/
theorem HasSublinearBoundary.asymptoticallyEqual_offsetSet {S T : Set (ℤ × ℤ)}
    (hS : HasSublinearBoundary S) (hST : AsymptoticallyEqual S T) (δ : ℤ × ℤ) :
    AsymptoticallyEqual (WythoffNim.offsetSet S δ) (WythoffNim.offsetSet T δ) := by
  set d : ℕ := δ.1.natAbs + δ.2.natAbs; have hS_ne := hS.nonempty
  apply asymptoticallyEqual_of_tendsto_symmDiff_div_left (offsetSet_nonempty_iff.2 hS_ne)
  have hprod : Tendsto
      (fun n : ℕ ↦ ((ballCount (symmDiff S T) (n + d) : ℝ) / (ballCount S (n + d) : ℝ)) *
        ((ballCount S ((n - d) + 2 * d) : ℝ) / (ballCount S (n - d) : ℝ))) atTop (nhds 0) := by
    simpa using (hST.tendsto_symmDiff_div_left.comp (tendsto_add_atTop_nat d)).mul
      ((hS (2 * d)).comp (tendsto_sub_nat_atTop d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (by filter_upwards with n; positivity) ?_
  filter_upwards [eventually_ge_atTop d,
      (tendsto_sub_nat_atTop d).eventually (eventually_pos_ballCount hS_ne),
      (tendsto_add_atTop_nat d).eventually (eventually_pos_ballCount hS_ne)]
      with n hnd hpos_sub hpos_add
  have h1 : ballCount (symmDiff (WythoffNim.offsetSet S δ) (WythoffNim.offsetSet T δ)) n ≤
      ballCount (symmDiff S T) (n + d) := by
    rw [← offsetSet_symmDiff]; simpa [d, add_assoc] using ballCount_offsetSet_le (symmDiff S T) δ n
  have h2 := ballCount_sub_le_offsetSet S δ hnd
  have hpos1 : (0 : ℝ) < (ballCount S (n - d) : ℝ) := Nat.cast_pos.2 hpos_sub
  have hpos2 : (0 : ℝ) < (ballCount (WythoffNim.offsetSet S δ) n : ℝ) :=
    hpos1.trans_le (by exact_mod_cast h2)
  have hne_add : (ballCount S (n + d) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos_add.ne'
  rw [show n - d + 2 * d = n + d by omega]
  calc _ ≤ (ballCount (symmDiff S T) (n + d) : ℝ) / (ballCount S (n - d) : ℝ) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos2.le).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 (by exact_mod_cast h2))
    _ = _ := by field_simp [hne_add]

/-- The sublinear-boundary property is invariant under asymptotic equality. -/
theorem HasSublinearBoundary.of_asymptoticallyEqual {S T : Set (ℤ × ℤ)}
    (hS : HasSublinearBoundary S) (hST : AsymptoticallyEqual S T) : HasSublinearBoundary T := by
  intro r; have hS_ne := hS.nonempty; have hT_ne := hST.inter_nonempty.mono Set.inter_subset_right
  refine (by simpa using ((hST.tendsto_ballCount_div.comp (tendsto_add_atTop_nat r)).mul
    (hS r)).mul (asymptoticallyEqual_symm hST).tendsto_ballCount_div :
    Tendsto (fun n : ℕ ↦ ((ballCount T (n + r) : ℝ) / (ballCount S (n + r) : ℝ)) *
      ((ballCount S (n + r) : ℝ) / (ballCount S n : ℝ)) *
      ((ballCount S n : ℝ) / (ballCount T n : ℝ))) atTop (nhds 1)).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat r).eventually (eventually_pos_ballCount hS_ne),
      eventually_pos_ballCount hS_ne, eventually_pos_ballCount hT_ne] with n hSr hS0 hT0
  field_simp [Nat.cast_ne_zero.2 hSr.ne', Nat.cast_ne_zero.2 hS0.ne', Nat.cast_ne_zero.2 hT0.ne']

end SublinearBoundary

/-! ## Natural Wythoff beams, linear growth, and offset uniqueness -/

section WythoffUniqueness

/-- Upper Wythoff Beatty beam $\{(\lfloor n \varphi \rfloor, \lfloor n \varphi^2 \rfloor)\}$. -/
def upperBeamInt : Set (ℤ × ℤ) :=
  {z | ∃ n : ℕ, z = ((Beatty.natSeq Real.goldenRatio n : ℤ),
    (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ))}

/-- Definitional unfolding of `upperBeamInt`. -/
theorem upperBeamInt_def : upperBeamInt =
    {z | ∃ n : ℕ, z = ((Beatty.natSeq Real.goldenRatio n : ℤ),
      (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ))} := rfl

/-- Lower Wythoff Beatty beam $\{(\lfloor n \varphi^2 \rfloor, \lfloor n \varphi \rfloor)\}$. -/
def lowerBeamInt : Set (ℤ × ℤ) :=
  {z | ∃ n : ℕ, z = ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ),
    (Beatty.natSeq Real.goldenRatio n : ℤ))}

/-- Definitional unfolding of `lowerBeamInt`. -/
theorem lowerBeamInt_def : lowerBeamInt =
    {z | ∃ n : ℕ, z = ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ),
      (Beatty.natSeq Real.goldenRatio n : ℤ))} := rfl

/-- Natural Wythoff P-positions in $\mathbb{Z}^2$ (union of upper and lower Beatty beams). -/
def wythoffIntSet : Set (ℤ × ℤ) :=
  {z | ∃ n : ℕ, z = ((Beatty.natSeq Real.goldenRatio n : ℤ),
      (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ)) ∨
    z = ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ), (Beatty.natSeq Real.goldenRatio n : ℤ))}

/-- Definitional unfolding of `wythoffIntSet`. -/
theorem wythoffIntSet_def : wythoffIntSet =
    {z | ∃ n : ℕ, z = ((Beatty.natSeq Real.goldenRatio n : ℤ),
        (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ)) ∨
      z = ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ),
        (Beatty.natSeq Real.goldenRatio n : ℤ))} := rfl

/-- Characterization of membership in `wythoffIntSet`. -/
theorem mem_wythoffIntSet_iff {z : ℤ × ℤ} :
    z ∈ wythoffIntSet ↔ ∃ n : ℕ,
      z = ((Beatty.natSeq Real.goldenRatio n : ℤ),
        (Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ)) ∨
      z = ((Beatty.natSeq (Real.goldenRatio ^ 2) n : ℤ),
        (Beatty.natSeq Real.goldenRatio n : ℤ)) := Iff.rfl

/-- The natural Wythoff P-positions decompose as the union of the upper and lower beams. -/
theorem wythoffIntSet_eq_union : wythoffIntSet = upperBeamInt ∪ lowerBeamInt := by
  ext z; simp only [wythoffIntSet, upperBeamInt, lowerBeamInt, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨n, hn | hn⟩; exacts [Or.inl ⟨n, hn⟩, Or.inr ⟨n, hn⟩],
    by rintro (⟨n, hn⟩ | ⟨n, hn⟩); exacts [⟨n, Or.inl hn⟩, ⟨n, Or.inr hn⟩]⟩

/-- The set of natural Wythoff P-positions is nonempty. -/
theorem wythoffIntSet_nonempty : wythoffIntSet.Nonempty := ⟨(0, 0), 0, Or.inl (by simp)⟩

private lemma natSeq_goldenRatio_sq (n : ℕ) :
    Beatty.natSeq (Real.goldenRatio ^ 2) n = Beatty.natSeq Real.goldenRatio n + n := by
  rw [← Beatty.fraenkelBeta_one, Beatty.natSeq_fraenkelBeta, Beatty.fraenkelAlpha_one]; ring

/-- The upper and lower Wythoff beams intersect solely at $(0, 0)$. -/
theorem upperBeamInt_inter_lowerBeamInt : upperBeamInt ∩ lowerBeamInt = {(0, 0)} := by
  ext z; simp only [Set.mem_inter_iff, upperBeamInt, lowerBeamInt, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
    simp only [natSeq_goldenRatio_sq, Nat.cast_add] at h1 h2
    obtain rfl : n = 0 := by omega
    simp
  · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

private lemma ballCount_swap_le {S₁ S₂ : Set (ℤ × ℤ)} (hmap : ∀ p ∈ S₁, p.swap ∈ S₂) (n : ℕ) :
    ballCount S₁ n ≤ ballCount S₂ n := by
  classical
  rw [ballCount_eq_card, ballCount_eq_card]
  refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_inj.1 h)
  simp only [Finset.mem_coe, Finset.mem_filter, mem_latticeBall_iff, Prod.fst_swap,
    Prod.snd_swap] at hp ⊢
  exact ⟨by linarith [hp.1], hmap p hp.2⟩

/-- By coordinate swap symmetry, the lower and upper Wythoff beams have equal ball counts. -/
theorem ballCount_lowerBeamInt_eq (n : ℕ) :
    ballCount lowerBeamInt n = ballCount upperBeamInt n := by
  refine le_antisymm (ballCount_swap_le ?_ n) (ballCount_swap_le ?_ n) <;>
    exact fun _ ⟨k, hk⟩ ↦ ⟨k, hk ▸ rfl⟩

/-- Exact relation between the ball count of `wythoffIntSet` and `upperBeamInt`. -/
theorem ballCount_wythoffIntSet_add_one (n : ℕ) :
    ballCount wythoffIntSet n + 1 = 2 * ballCount upperBeamInt n := by
  have h := ballCount_union_add_inter upperBeamInt lowerBeamInt n
  rw [← wythoffIntSet_eq_union, upperBeamInt_inter_lowerBeamInt] at h
  have h00 : ballCount {(0, 0)} n = 1 := by
    classical
    rw [ballCount_eq_card, show (latticeBall n).filter (· ∈ ({(0, 0)} : Set (ℤ × ℤ))) = {(0, 0)}
      from Finset.ext fun p ↦ by simp only [Finset.mem_filter, mem_latticeBall_iff,
        Set.mem_singleton_iff, Finset.mem_singleton]; exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩,
      Finset.card_singleton]
  rw [h00, ballCount_lowerBeamInt_eq] at h; omega

private noncomputable def upperBeamPt (k : ℕ) : ℤ × ℤ :=
  ((Beatty.natSeq Real.goldenRatio k : ℤ), (Beatty.natSeq (Real.goldenRatio ^ 2) k : ℤ))

private lemma upperBeamPt_injective : Function.Injective upperBeamPt := fun _ _ hij ↦
  Beatty.natSeq_injective Real.one_lt_goldenRatio (Int.ofNat.inj (congrArg Prod.fst hij))

private lemma sq_goldenRatio_add_pow_four :
    Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4 = 4 * Real.goldenRatio + 3 := by
  have hsq := Real.goldenRatio_sq
  have h4 : Real.goldenRatio ^ 4 = (Real.goldenRatio + 1) ^ 2 := by rw [← hsq]; ring
  nlinarith

private lemma natSeq_upper_le (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    (Beatty.natSeq r k : ℝ) ≤ (k : ℝ) * r := by
  rw [Beatty.natSeq_def]; exact Nat.floor_le (mul_nonneg k.cast_nonneg hr)

private lemma natSeq_lower_gt (r : ℝ) (k : ℕ) : (k : ℝ) * r - 1 < (Beatty.natSeq r k : ℝ) := by
  have hlt := Nat.lt_floor_add_one ((k : ℝ) * r); rw [← Beatty.natSeq_def] at hlt; linarith

private lemma ballCount_upperBeamInt_nat_bounds (n : ℕ) :
    let C := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
    ⌊(n : ℝ) / C⌋₊ + 1 ≤ ballCount upperBeamInt n ∧
      ballCount upperBeamInt n ≤ ⌊(n : ℝ) / C⌋₊ + 2 := by
  classical
  dsimp only; set C : ℝ := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
  have hC2_pos : 0 < Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4 := by positivity
  have hC_pos : 0 < C := Real.sqrt_pos.2 hC2_pos
  have hC_sq : C ^ 2 = Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4 := Real.sq_sqrt hC2_pos.le
  have hφ_pos := Real.goldenRatio_pos; have hφ2_pos := sq_pos_of_pos hφ_pos
  rw [ballCount_eq_card]; constructor
  · have himg : (Finset.range (⌊(n : ℝ) / C⌋₊ + 1)).image upperBeamPt ⊆
        (latticeBall n).filter (· ∈ upperBeamInt) := by
      intro z hz; rcases Finset.mem_image.1 hz with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
      have hkC : (k : ℝ) * C ≤ (n : ℝ) := (le_div_iff₀ hC_pos).1
        ((Nat.cast_le.2 (by omega : k ≤ ⌊(n : ℝ) / C⌋₊)).trans
          (Nat.floor_le (div_nonneg n.cast_nonneg hC_pos.le)))
      have hx_le := natSeq_upper_le Real.goldenRatio hφ_pos.le k
      have hy_le := natSeq_upper_le (Real.goldenRatio ^ 2) hφ2_pos.le k
      have hnormR : ((Beatty.natSeq Real.goldenRatio k : ℝ)) ^ 2 +
          ((Beatty.natSeq (Real.goldenRatio ^ 2) k : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := calc
        _ ≤ ((k : ℝ) * Real.goldenRatio) ^ 2 + ((k : ℝ) * Real.goldenRatio ^ 2) ^ 2 := by gcongr
        _ = ((k : ℝ) * C) ^ 2 := by
            rw [show ((k : ℝ) * C) ^ 2 = (k : ℝ) ^ 2 * C ^ 2 by ring, hC_sq]; ring
        _ ≤ (n : ℝ) ^ 2 := by nlinarith [mul_nonneg k.cast_nonneg hC_pos.le]
      exact Finset.mem_filter.2
        ⟨mem_latticeBall_iff.2 (by dsimp [upperBeamPt]; exact_mod_cast hnormR), ⟨k, rfl⟩⟩
    simpa [Finset.card_image_of_injective _ upperBeamPt_injective] using Finset.card_le_card himg
  · have hsub : (latticeBall n).filter (· ∈ upperBeamInt) ⊆
        (Finset.range (⌊(n : ℝ) / C⌋₊ + 2)).image upperBeamPt := by
      intro z hz; rw [Finset.mem_filter, mem_latticeBall_iff] at hz
      rcases hz.2 with ⟨k, rfl⟩; refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, rfl⟩
      set x : ℝ := (Beatty.natSeq Real.goldenRatio k : ℝ)
      set y : ℝ := (Beatty.natSeq (Real.goldenRatio ^ 2) k : ℝ)
      have hnormR : x ^ 2 + y ^ 2 ≤ (n : ℝ) ^ 2 := by
        dsimp only [x, y]; exact_mod_cast (by simpa using hz.1 :
          (Beatty.natSeq Real.goldenRatio k : ℤ) ^ 2 +
            (Beatty.natSeq (Real.goldenRatio ^ 2) k : ℤ) ^ 2 ≤ (n : ℤ) ^ 2)
      have hcs : (x * Real.goldenRatio + y * Real.goldenRatio ^ 2) ^ 2 ≤
          (x ^ 2 + y ^ 2) * C ^ 2 := by
        rw [hC_sq]; nlinarith [sq_nonneg (x * Real.goldenRatio ^ 2 - y * Real.goldenRatio)]
      have hle_nC : x * Real.goldenRatio + y * Real.goldenRatio ^ 2 ≤ (n : ℝ) * C := by
        nlinarith [hcs, hnormR, hC2_pos, mul_nonneg n.cast_nonneg hC_pos.le]
      have hdot_gt : (k : ℝ) * C ^ 2 - (Real.goldenRatio + Real.goldenRatio ^ 2) <
          x * Real.goldenRatio + y * Real.goldenRatio ^ 2 := by
        rw [hC_sq]
        linarith [mul_lt_mul_of_pos_right (natSeq_lower_gt Real.goldenRatio k) hφ_pos,
          mul_lt_mul_of_pos_right (natSeq_lower_gt (Real.goldenRatio ^ 2) k) hφ2_pos]
      have hφ_sum_lt : Real.goldenRatio + Real.goldenRatio ^ 2 < C ^ 2 := by
        rw [hC_sq, sq_goldenRatio_add_pow_four, Real.goldenRatio_sq]; linarith
      have hk_sub_lt : (k : ℝ) - 1 < (n : ℝ) / C := (lt_div_iff₀ hC_pos).2 (by nlinarith [sq C])
      exact_mod_cast (by push_cast; linarith [Nat.lt_floor_add_one ((n : ℝ) / C)] :
        (k : ℝ) < ((⌊(n : ℝ) / C⌋₊ + 2 : ℕ) : ℝ))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- Linear growth bounds for `upperBeamInt` with slope $1 / \sqrt{\varphi^2 + \varphi^4}$. -/
theorem ballCount_upperBeamInt_bounds (n : ℕ) :
    let C := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
    (n : ℝ) / C ≤ (ballCount upperBeamInt n : ℝ) ∧
      (ballCount upperBeamInt n : ℝ) ≤ (n : ℝ) / C + 2 := by
  intro C; obtain ⟨hlo, hhi⟩ := ballCount_upperBeamInt_nat_bounds n
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hloR : (⌊(n : ℝ) / C⌋₊ : ℝ) + 1 ≤ (ballCount upperBeamInt n : ℝ) := by exact_mod_cast hlo
  have hhiR : (ballCount upperBeamInt n : ℝ) ≤ (⌊(n : ℝ) / C⌋₊ : ℝ) + 2 := by exact_mod_cast hhi
  exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) / C)],
    by linarith [Nat.floor_le (div_nonneg n.cast_nonneg hC_pos.le)]⟩

/-- Linear growth bounds for `lowerBeamInt` with slope $1 / \sqrt{\varphi^2 + \varphi^4}$. -/
theorem ballCount_lowerBeamInt_bounds (n : ℕ) :
    let C := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
    (n : ℝ) / C ≤ (ballCount lowerBeamInt n : ℝ) ∧
      (ballCount lowerBeamInt n : ℝ) ≤ (n : ℝ) / C + 2 := by
  simpa [ballCount_lowerBeamInt_eq] using ballCount_upperBeamInt_bounds n

/-- Linear growth bounds for `wythoffIntSet` with slope $2 / \sqrt{\varphi^2 + \varphi^4}$. -/
theorem ballCount_wythoffIntSet_bounds (n : ℕ) :
    let C := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
    2 * (n : ℝ) / C - 1 ≤ (ballCount wythoffIntSet n : ℝ) ∧
      (ballCount wythoffIntSet n : ℝ) ≤ 2 * (n : ℝ) / C + 3 := by
  intro C; obtain ⟨hlo, hhi⟩ := ballCount_upperBeamInt_bounds n
  have hadd : (ballCount wythoffIntSet n : ℝ) + 1 = 2 * (ballCount upperBeamInt n : ℝ) := by
    exact_mod_cast ballCount_wythoffIntSet_add_one n
  rw [mul_div_assoc]; exact ⟨by linarith, by linarith⟩

private lemma sqrt_goldenRatio_norm_lt :
    Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4) < 7 / 2 := by
  rw [sq_goldenRatio_add_pow_four, Real.sqrt_lt' (by norm_num)]; linarith [Real.goldenRatio_lt_two]

/-- For $n \ge 14$, the natural Wythoff ball count satisfies $\frac{1}{2} n \le |B \cap B_n|$. -/
theorem half_mul_le_ballCount_wythoffIntSet {n : ℕ} (hn : 14 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ≤ (ballCount wythoffIntSet n : ℝ) := by
  set C : ℝ := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC_lt := sqrt_goldenRatio_norm_lt
  have hnR : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : (1 / 2 : ℝ) * (n : ℝ) + 1 ≤ 2 * (n : ℝ) / C := (le_div_iff₀ hC_pos).2 (by nlinarith)
  linarith [(ballCount_wythoffIntSet_bounds n).1]

/-- Explicit linear lower bound on the ball count of `wythoffIntSet`. -/
theorem exists_linear_lowerBound_wythoffIntSet :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ≤ (ballCount wythoffIntSet n : ℝ) :=
  ⟨1 / 2, by norm_num, 14, fun _ hn ↦ half_mul_le_ballCount_wythoffIntSet hn⟩

/-- The natural Wythoff P-positions have sublinear boundary. -/
theorem hasSublinearBoundary_wythoffIntSet : HasSublinearBoundary wythoffIntSet := by
  intro r; set C : ℝ := Real.sqrt (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 4)
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hne : 2 / C ≠ 0 := div_ne_zero two_ne_zero hC_pos.ne'
  have hnum : Tendsto (fun n : ℕ ↦ 2 / C + (2 * (r : ℝ) / C + 3) / (n : ℝ))
      atTop (nhds (2 / C)) := by
    simpa using (tendsto_const_nhds (x := 2 / C)).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (r : ℝ) / C + 3))
  have hden : Tendsto (fun n : ℕ ↦ 2 / C - 1 / (n : ℝ)) atTop (nhds (2 / C)) := by
    simpa using (tendsto_const_nhds (x := 2 / C)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdiv : Tendsto (fun n : ℕ ↦ (2 / C + (2 * (r : ℝ) / C + 3) / (n : ℝ)) /
      (2 / C - 1 / (n : ℝ))) atTop (nhds ((2 / C) / (2 / C))) := hnum.div hden hne
  rw [div_self hne] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
  · filter_upwards [eventually_pos_ballCount wythoffIntSet_nonempty] with n hn
    exact (one_le_div (Nat.cast_pos.2 hn)).2
      (by exact_mod_cast ballCount_le_ballCount_of_le (Nat.le_add_right n r))
  · filter_upwards [eventually_ge_atTop 14] with n hn
    have hpos_bc : (0 : ℝ) < ballCount wythoffIntSet n :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.2 (by omega)))
        (half_mul_le_ballCount_wythoffIntSet hn)
    have hlo_pos : 0 < 2 * (n : ℝ) / C - 1 := by
      have hClt : C < 7 / 2 := sqrt_goldenRatio_norm_lt
      have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact sub_pos.2 ((one_lt_div hC_pos).2 (by linarith))
    have hfrac_hi :=
      (div_le_div_of_nonneg_right (ballCount_wythoffIntSet_bounds (n + r)).2 hpos_bc.le).trans
        (div_le_div_of_nonneg_left (by positivity) hlo_pos (ballCount_wythoffIntSet_bounds n).1)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have heq : (2 * ((n + r : ℕ) : ℝ) / C + 3) / (2 * (n : ℝ) / C - 1) =
        (2 / C + (2 * (r : ℝ) / C + 3) / (n : ℝ)) / (2 / C - 1 / (n : ℝ)) := by
      push_cast; field_simp [hn_ne, hC_pos.ne']; ring
    exact hfrac_hi.trans_eq heq

private lemma goldenRatio_linear_ne_zero {a b : ℤ} (h : (a, b) ≠ (0, 0)) :
    (b : ℝ) - Real.goldenRatio * (a : ℝ) ≠ 0 := by
  intro heq; by_cases ha : a = 0
  · subst ha; simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_eq_zero] at heq
    exact h (Prod.ext rfl heq)
  · exact Real.goldenRatio_irrational.ne_rat (b / a)
      (by push_cast; exact eq_div_of_mul_eq (Int.cast_ne_zero.2 ha) (by linarith))

private lemma swap_mem_upperBeamInt {p : ℤ × ℤ} (hp : p ∈ lowerBeamInt) :
    p.swap ∈ upperBeamInt := by rcases hp with ⟨k, rfl⟩; exact ⟨k, rfl⟩

private lemma swap_mem_lowerBeamInt {p : ℤ × ℤ} (hp : p ∈ upperBeamInt) :
    p.swap ∈ lowerBeamInt := by rcases hp with ⟨k, rfl⟩; exact ⟨k, rfl⟩

private lemma upperBeamInt_line_dist {p : ℤ × ℤ} (hp : p ∈ upperBeamInt) :
    -1 < (p.2 : ℝ) - Real.goldenRatio * (p.1 : ℝ) ∧
      (p.2 : ℝ) - Real.goldenRatio * (p.1 : ℝ) < Real.goldenRatio := by
  rcases hp with ⟨k, rfl⟩
  have hφ := Real.goldenRatio_pos; dsimp only; push_cast
  exact ⟨by nlinarith [natSeq_upper_le Real.goldenRatio hφ.le k,
      natSeq_lower_gt (Real.goldenRatio ^ 2) k],
    by nlinarith [natSeq_lower_gt Real.goldenRatio k,
      natSeq_upper_le (Real.goldenRatio ^ 2) (sq_nonneg _) k]⟩

private lemma lowerBeamInt_line_dist {p : ℤ × ℤ} (hp : p ∈ lowerBeamInt) :
    -1 < (p.1 : ℝ) - Real.goldenRatio * (p.2 : ℝ) ∧
      (p.1 : ℝ) - Real.goldenRatio * (p.2 : ℝ) < Real.goldenRatio := by
  simpa using upperBeamInt_line_dist (swap_mem_upperBeamInt hp)

private lemma abs_le_of_cross_beams {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : |y - Real.goldenRatio * x| ≤ a) (h2 : |x - Real.goldenRatio * y| ≤ b) :
    |x| ≤ a + b ∧ |y| ≤ a + b := by
  have hφ_pos := Real.goldenRatio_pos; have hsq := Real.goldenRatio_sq
  have hstep : ∀ {z u v c d : ℝ}, 0 ≤ c → 0 ≤ d →
      Real.goldenRatio * z = -(Real.goldenRatio * u + v) → |u| ≤ c → |v| ≤ d → |z| ≤ c + d := by
    intro z u v c d hc hd hz hu hv
    have h4 : |Real.goldenRatio * u + v| ≤ Real.goldenRatio * c + d :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hφ_pos]; gcongr)
    have h3 : Real.goldenRatio * |z| = |Real.goldenRatio * u + v| := by
      rw [← abs_of_pos hφ_pos, ← abs_mul, abs_of_pos hφ_pos, hz, abs_neg]
    exact le_of_mul_le_mul_left (by nlinarith [Real.one_lt_goldenRatio]) hφ_pos
  have hid : ∀ s t : ℝ, Real.goldenRatio * s =
      -(Real.goldenRatio * (t - Real.goldenRatio * s) + (s - Real.goldenRatio * t)) :=
    fun s t ↦ by calc Real.goldenRatio * s = (Real.goldenRatio ^ 2 - 1) * s := by rw [hsq]; ring
      _ = _ := by ring
  exact ⟨hstep ha hb (hid x y) h1 h2, (hstep hb ha (hid y x) h2 h1).trans_eq (add_comm _ _)⟩

private lemma mul_linear_gt {m : ℕ} {a b ε : ℝ} (hε : 0 < ε)
    (hm : (1 + Real.goldenRatio) / ε < (m : ℝ)) (hε_le : ε ≤ |b - Real.goldenRatio * a|) :
    1 + Real.goldenRatio < |(m : ℝ) * b - Real.goldenRatio * ((m : ℝ) * a)| := by
  have hmul : 1 + Real.goldenRatio < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hm
  have habs : (m : ℝ) * |b - Real.goldenRatio * a| =
      |(m : ℝ) * b - Real.goldenRatio * ((m : ℝ) * a)| := by
    conv_lhs => rw [← abs_of_nonneg (m.cast_nonneg : (0 : ℝ) ≤ m), ← abs_mul]
    congr 1; ring
  exact lt_of_lt_of_le hmul ((mul_le_mul_of_nonneg_left hε_le m.cast_nonneg).trans_eq habs)

private lemma wythoff_asymptoticallyEqual_mul_offsetSet {δ : ℤ × ℤ}
    (h : AsymptoticallyEqual wythoffIntSet (offsetSet wythoffIntSet δ)) (m : ℕ) :
    AsymptoticallyEqual wythoffIntSet (offsetSet wythoffIntSet ((m : ℤ) * δ.1, (m : ℤ) * δ.2)) := by
  induction m with
  | zero => simpa using asymptoticallyEqual_refl wythoffIntSet_nonempty
  | succ m ih =>
    have hstep := hasSublinearBoundary_wythoffIntSet.asymptoticallyEqual_offsetSet ih δ
    rw [offsetSet_offsetSet, show ((m : ℤ) * δ.1 + δ.1, (m : ℤ) * δ.2 + δ.2) =
      (((m + 1 : ℕ) : ℤ) * δ.1, ((m + 1 : ℕ) : ℤ) * δ.2) by ext <;> push_cast <;> ring] at hstep
    exact asymptoticallyEqual_trans h hstep

private lemma cross_beam_point_bound {p δ' : ℤ × ℤ} (hp : p ∈ upperBeamInt)
    (hq : (p.1 - δ'.1, p.2 - δ'.2) ∈ lowerBeamInt) :
    |(p.1 : ℝ)| ≤ 2 * Real.goldenRatio + |(δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)| ∧
      |(p.2 : ℝ)| ≤ 2 * Real.goldenRatio + |(δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)| := by
  have ha := upperBeamInt_line_dist hp; have hb := lowerBeamInt_line_dist hq
  have hA : |(p.2 : ℝ) - Real.goldenRatio * (p.1 : ℝ)| ≤ Real.goldenRatio :=
    abs_le.2 ⟨by linarith [Real.one_lt_goldenRatio, ha.1], ha.2.le⟩
  have hb_abs : |((p.1 - δ'.1 : ℤ) : ℝ) - Real.goldenRatio * ((p.2 - δ'.2 : ℤ) : ℝ)| ≤
      Real.goldenRatio := abs_le.2 ⟨by linarith [Real.one_lt_goldenRatio, hb.1], hb.2.le⟩
  have hB : |(p.1 : ℝ) - Real.goldenRatio * (p.2 : ℝ)| ≤
      Real.goldenRatio + |(δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)| := by
    rw [show (p.1 : ℝ) - Real.goldenRatio * (p.2 : ℝ) =
      (((p.1 - δ'.1 : ℤ) : ℝ) - Real.goldenRatio * ((p.2 - δ'.2 : ℤ) : ℝ)) +
      ((δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)) by push_cast; ring]
    linarith [abs_add_le (((p.1 - δ'.1 : ℤ) : ℝ) - Real.goldenRatio * ((p.2 - δ'.2 : ℤ) : ℝ))
      ((δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ))]
  have hxy := abs_le_of_cross_beams Real.goldenRatio_pos.le (by positivity) hA hB
  exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩

private lemma same_upper_beam_abs_lt {p q : ℤ × ℤ} (hp : p ∈ upperBeamInt)
    (hq : q ∈ upperBeamInt) :
    |((p.2 - q.2 : ℤ) : ℝ) - Real.goldenRatio * ((p.1 - q.1 : ℤ) : ℝ)| < 1 + Real.goldenRatio := by
  have ha := upperBeamInt_line_dist hp; have hb := upperBeamInt_line_dist hq
  rw [show ((p.2 - q.2 : ℤ) : ℝ) - Real.goldenRatio * ((p.1 - q.1 : ℤ) : ℝ) =
      ((p.2 : ℝ) - Real.goldenRatio * (p.1 : ℝ)) -
      ((q.2 : ℝ) - Real.goldenRatio * (q.1 : ℝ)) by push_cast; ring, abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Natural Wythoff's Nim is not asymptotically equal to any nontrivial translation of itself. -/
theorem eq_zero_of_asymptoticallyEqual_offsetSet_wythoffIntSet {δ : ℤ × ℤ}
    (h : AsymptoticallyEqual wythoffIntSet (offsetSet wythoffIntSet δ)) : δ = (0, 0) := by
  by_contra hδ
  have hδ_swap : (δ.2, δ.1) ≠ (0, 0) := fun heq ↦
    hδ (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  set ε : ℝ := min |(δ.2 : ℝ) - Real.goldenRatio * (δ.1 : ℝ)|
    |(δ.1 : ℝ) - Real.goldenRatio * (δ.2 : ℝ)|
  have hε : 0 < ε := lt_min (abs_pos.2 (goldenRatio_linear_ne_zero hδ))
    (abs_pos.2 (goldenRatio_linear_ne_zero hδ_swap))
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 + Real.goldenRatio) / ε)
  set δ' : ℤ × ℤ := ((m : ℤ) * δ.1, (m : ℤ) * δ.2)
  have hm1 : 1 + Real.goldenRatio < |(δ'.2 : ℝ) - Real.goldenRatio * (δ'.1 : ℝ)| := by
    simpa [δ'] using mul_linear_gt hε hm (min_le_left _ _)
  have hm2 : 1 + Real.goldenRatio < |(δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)| := by
    simpa [δ'] using mul_linear_gt hε hm (min_le_right _ _)
  have hfin : (wythoffIntSet ∩ offsetSet wythoffIntSet δ').Finite := by
    set R : ℝ := 2 * Real.goldenRatio + |(δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ)| +
      |(δ'.2 : ℝ) - Real.goldenRatio * (δ'.1 : ℝ)|
    set N : ℤ := ⌈R⌉
    refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet).subset ?_
    intro p ⟨hpB, hpB'⟩
    rw [mem_offsetSet_iff] at hpB'; rw [wythoffIntSet_eq_union] at hpB hpB'
    have hbounds : |(p.1 : ℝ)| ≤ R ∧ |(p.2 : ℝ)| ≤ R := by
      rcases hpB with hp_up | hp_lo <;> rcases hpB' with hp'_up | hp'_lo
      · exact absurd (by simpa using same_upper_beam_abs_lt hp_up hp'_up) (not_lt.2 hm1.le)
      · have hxy := cross_beam_point_bound hp_up hp'_lo
        exact ⟨hxy.1.trans (by linarith [abs_nonneg ((δ'.2 : ℝ) - Real.goldenRatio * (δ'.1 : ℝ))]),
          hxy.2.trans (by linarith [abs_nonneg ((δ'.2 : ℝ) - Real.goldenRatio * (δ'.1 : ℝ))])⟩
      · have hyx := cross_beam_point_bound (δ' := δ'.swap) (swap_mem_upperBeamInt hp_lo)
          (swap_mem_lowerBeamInt hp'_up)
        have hswap_abs : |(δ'.swap.1 : ℝ) - Real.goldenRatio * (δ'.swap.2 : ℝ)| =
            |(δ'.2 : ℝ) - Real.goldenRatio * (δ'.1 : ℝ)| := rfl
        rw [hswap_abs] at hyx
        exact ⟨hyx.2.trans (by linarith [abs_nonneg ((δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ))]),
          hyx.1.trans (by linarith [abs_nonneg ((δ'.1 : ℝ) - Real.goldenRatio * (δ'.2 : ℝ))])⟩
      · exact absurd (by simpa [Prod.fst_swap, Prod.snd_swap] using
          same_upper_beam_abs_lt (swap_mem_upperBeamInt hp_lo) (swap_mem_upperBeamInt hp'_lo))
          (not_lt.2 hm2.le)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    have hmem : ∀ {x : ℤ}, |(x : ℝ)| ≤ R → -N ≤ x ∧ x ≤ N := fun {x} hx ↦
      ⟨by exact_mod_cast (by linarith [Int.le_ceil R, abs_le.1 hx] : -(N : ℝ) ≤ x),
        by exact_mod_cast (by linarith [Int.le_ceil R, abs_le.1 hx] : (x : ℝ) ≤ N)⟩
    exact ⟨hmem hbounds.1, hmem hbounds.2⟩
  obtain ⟨C₀, hC₀⟩ := ballCount_le_of_finite hfin
  have hzero : Tendsto (fun n : ℕ ↦ (ballCount (wythoffIntSet ∩ offsetSet wythoffIntSet δ') n : ℝ) /
      (ballCount (wythoffIntSet ∪ offsetSet wythoffIntSet δ') n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (C₀ : ℝ)))
      (by filter_upwards with n; positivity) ?_
    filter_upwards [eventually_ge_atTop 14] with n hn
    have hden : (1 / 2 : ℝ) * (n : ℝ) ≤
        (ballCount (wythoffIntSet ∪ offsetSet wythoffIntSet δ') n : ℝ) :=
      (half_mul_le_ballCount_wythoffIntSet hn).trans
        (Nat.cast_le.2 (ballCount_mono Set.subset_union_left n))
    calc _ ≤ (C₀ : ℝ) / ((1 / 2 : ℝ) * (n : ℝ)) := div_le_div₀ (Nat.cast_nonneg _)
          (by exact_mod_cast hC₀ n) (mul_pos (by norm_num) (Nat.cast_pos.2 (by omega))) hden
      _ = (2 * (C₀ : ℝ)) / (n : ℝ) := by ring
  exact absurd (tendsto_nhds_unique (wythoff_asymptoticallyEqual_mul_offsetSet h m) hzero)
    one_ne_zero

/-- Uniqueness of the asymptotic offset relative to natural Wythoff's Nim. -/
theorem unique_offset_of_asymptoticallyEqual_wythoffIntSet {A : Set (ℤ × ℤ)} {δ₁ δ₂ : ℤ × ℤ}
    (h₁ : AsymptoticallyEqual (offsetSet A δ₁) wythoffIntSet)
    (h₂ : AsymptoticallyEqual (offsetSet A δ₂) wythoffIntSet) : δ₁ = δ₂ := by
  set δ : ℤ × ℤ := (δ₂.1 - δ₁.1, δ₂.2 - δ₁.2)
  have hshift := hasSublinearBoundary_wythoffIntSet.asymptoticallyEqual_offsetSet
    (asymptoticallyEqual_symm h₁) δ
  have hA : offsetSet (offsetSet A δ₁) δ = offsetSet A δ₂ := by
    rw [offsetSet_offsetSet]; congr 1; ext <;> dsimp [δ] <;> ring
  have hzero := eq_zero_of_asymptoticallyEqual_offsetSet_wythoffIntSet
    (asymptoticallyEqual_symm (asymptoticallyEqual_trans (hA ▸ hshift) h₂))
  ext <;> [have h := congrArg Prod.fst hzero; have h := congrArg Prod.snd hzero] <;>
    (dsimp [δ] at h; omega)

end WythoffUniqueness

end WythoffNim
