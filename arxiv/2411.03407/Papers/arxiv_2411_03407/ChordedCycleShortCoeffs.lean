module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v3),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.CyclicPartitions

/-!
# Sufficiency: Short Chords, Cycle Edges, $q$-Chords, and Off-Residue Long Chords

First part of the sufficiency proof of Theorem `thm:main-theorem`: given a valid inequality
$b^\top x \le \beta$ satisfied at equality by all partition vectors $x^P$ attaining equality in
the $q$-chorded $k$-cycle inequality (with $2 \le q$, $2q \le k$, and $k \equiv 1 \pmod q$), we
deduce:

1. `psi_sum_eq_zero`, `sum_cyclicBlock`, `psi_sum_range_eq_zero`: general vanishing criterion for
   the difference-vector sums $b^\top \psi(i_0, a) = 0$.
2. `b_short_chord_eq_zero`: $b_{\{i, i+p\}} = 0$ for all $i \in \mathbb{Z}_k$ and
   $2 \le p \le q - 1$.
3. `b_cycleEdge_eq_and_qChord_eq_neg`: there exists $\lambda \in \mathbb{R}$ such that
   $b_{\{i, i+1\}} = \lambda$ and $b_{\{i, i+q\}} = -\lambda$ for all $i \in \mathbb{Z}_k$.
4. `b_sq_add_j_eq_zero`: for $k = m q + 1$ with $m \ge 4$, $1 \le s \le m - 3$, and
   $2 \le j \le q - 1$, $b_{\{i, i + s q + j\}} = 0$ for all $i \in \mathbb{Z}_k$.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v3`, Section 4,
  lines 194–258 and 316–328): short-chord equations `\eqref{eq:construction-short-chords}`,
  cycle-edge / $q$-chord identities, and off-residue long-chord construction
  `\eqref{eq:construction-long-chords}`.
-/

public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. General $\psi$-vanishing and block-summation helpers -/

section Helpers

/-- For $2 \le q$, $1 \le m$, and $k = m q + 1$, we have $\lceil k / q \rceil = m + 1$. -/
theorem ceil_div_mul_add_one {k q m : ℕ} (hq2 : 2 ≤ q) (hm1 : 1 ≤ m) (hk : k = m * q + 1) :
    Nat.ceil ((k : ℝ) / (q : ℝ)) = m + 1 := by
  rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hq_pos]
    have hm_sub : m + 1 - 1 = m := by omega
    rw [hm_sub]
    exact_mod_cast (by omega : m * q < k)
  · rw [div_le_iff₀ hq_pos]
    have hmul : ((m + 1 : ℕ) : ℝ) * (q : ℝ) = ((m * q + q : ℕ) : ℝ) := by push_cast; ring
    rw [hmul]
    exact_mod_cast (by omega : k ≤ m * q + q)

/-- Decomposition $k = m q + 1$ with $2 \le m$ and $\lceil k / q \rceil = m + 1$ when $2 \le q$,
$2q \le k$, and $k \equiv 1 \pmod q$. -/
theorem mod_one_div_decomp {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) (hk_mod : k % q = 1) :
    ∃ m : ℕ, k = m * q + 1 ∧ 2 ≤ m ∧ Nat.ceil ((k : ℝ) / (q : ℝ)) = m + 1 := by
  let m := k / q
  have hk_eq : k = m * q + 1 := by
    have hdm := Nat.div_add_mod k q
    rw [hk_mod, mul_comm] at hdm
    exact hdm.symm
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 1 := by omega
    have : k ≤ q + 1 := by nlinarith
    omega
  exact ⟨m, hk_eq, hm2, ceil_div_mul_add_one hq2 (by omega) hk_eq⟩

/-- Evaluating `blockStart (s :: rest) (r + 1)` without unfolding `blockStart`. -/
theorem blockStart_cons_succ (s : ℕ) (rest : List ℕ) {r : ℕ} (hr : r ≤ rest.length) :
    blockStart (s :: rest) (r + 1) = s + blockStart rest r := by
  induction r with
  | zero =>
    rw [blockStart_succ (s :: rest) (by simp), blockStart_zero, blockStart_zero]
    simp
  | succ r ih =>
    have hr' : r < rest.length := by omega
    rw [blockStart_succ (s :: rest) (by simp; omega), ih hr'.le,
      blockStart_succ rest hr', List.getElem_cons_succ]
    omega

/-- Evaluating `blockStart (List.replicate n q ++ tail) n = n * q`. -/
theorem blockStart_replicate_append (n q : ℕ) (tail : List ℕ) :
    blockStart (List.replicate n q ++ tail) n = n * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append,
      blockStart_cons_succ q (List.replicate n q ++ tail) (by simp), ih]
    ring

/-- Sum of `f` over `cyclicBlock hk i₀ sizes r` rewritten as a sum over `Finset.range sizes[r]`.
-/
theorem sum_cyclicBlock {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k) {sizes : List ℕ}
    (hsum : sizes.sum = k) {r : ℕ} (hr : r < sizes.length) (f : ZMod k → ℝ) :
    ∑ u ∈ cyclicBlock hk i₀ sizes r, f u =
      ∑ d ∈ Finset.range sizes[r], f (i₀ + ((blockStart sizes r + d : ℕ) : ZMod k)) := by
  let _ : NeZero k := ⟨by omega⟩
  have hle : blockStart sizes r + sizes[r] ≤ k := hsum ▸ blockStart_add_le_sum hr
  have hcb : cyclicBlock hk i₀ sizes r =
      (Finset.range sizes[r]).image fun d : ℕ ↦
        i₀ + ((blockStart sizes r + d : ℕ) : ZMod k) := by
    ext x
    rw [mem_cyclicBlock_exists hk i₀ sizes hr, Finset.mem_image]
    simp only [Finset.mem_range, eq_comm]
  rw [hcb, Finset.sum_image]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
  have hval := congrArg ZMod.val (add_left_cancel heq)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- General $\psi$-vanishing criterion: if $b^\top x^P = \beta$ on all partitions attaining equality
in the $q$-chorded $k$-cycle inequality, then $b^\top \psi(i_0, a) = 0$ for every $kq$-feasible
size list and merged pair `r₁ < r₂` with both cyclic gaps at least `q`. -/
theorem psi_sum_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i₀ : ZMod k) {sizes : List ℕ} (hsum : sizes.sum = k)
    (hpos : ∀ s ∈ sizes, 1 ≤ s) (hle : ∀ s ∈ sizes, s ≤ q)
    (hlen : sizes.length = Nat.ceil ((k : ℝ) / (q : ℝ)))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < sizes.length)
    (hgap_fwd : q ≤ blockStart sizes r₂ - (blockStart sizes r₁ + sizes[r₁]))
    (hgap_bwd : q ≤ k - (blockStart sizes r₂ + sizes[r₂]) + blockStart sizes r₁) :
    ∑ u ∈ cyclicBlock (by omega : 2 ≤ k) i₀ sizes r₁,
      ∑ v ∈ cyclicBlock (by omega : 2 ≤ k) i₀ sizes r₂,
        b (zmodEdge (by omega : 2 ≤ k) u v) = 0 := by
  let hk : 2 ≤ k := by omega
  have h1 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i₀ hsum hpos hle hlen)
  have h2 := hb_eq _ (qChordedCycle_dotProduct_mergedCyclicPartition hq2 hqk i₀
    hsum hpos hle hlen hr12 hr2 hgap_fwd hgap_bwd)
  have hsub := dotProduct_mergedCyclicPartition_sub hk i₀ hsum hr12 hr2 b
  rw [dotProduct_sub, h2, h1, sub_self] at hsub
  exact hsub.symm

/-- Range-indexed form of `psi_sum_eq_zero`. -/
theorem psi_sum_range_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i₀ : ZMod k) {sizes : List ℕ} (hsum : sizes.sum = k)
    (hpos : ∀ s ∈ sizes, 1 ≤ s) (hle : ∀ s ∈ sizes, s ≤ q)
    (hlen : sizes.length = Nat.ceil ((k : ℝ) / (q : ℝ)))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < sizes.length)
    (hgap_fwd : q ≤ blockStart sizes r₂ - (blockStart sizes r₁ + sizes[r₁]))
    (hgap_bwd : q ≤ k - (blockStart sizes r₂ + sizes[r₂]) + blockStart sizes r₁) :
    ∑ α ∈ Finset.range sizes[r₁], ∑ γ ∈ Finset.range sizes[r₂],
      b (zmodEdge (by omega : 2 ≤ k)
        (i₀ + ((blockStart sizes r₁ + α : ℕ) : ZMod k))
        (i₀ + ((blockStart sizes r₂ + γ : ℕ) : ZMod k))) = 0 := by
  let hk : 2 ≤ k := by omega
  have h := psi_sum_eq_zero hq2 hqk hb_eq i₀ hsum hpos hle hlen hr12 hr2 hgap_fwd hgap_bwd
  rw [sum_cyclicBlock hk i₀ hsum (hr12.trans hr2)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact (sum_cyclicBlock hk i₀ hsum hr2
    (fun v ↦ b (zmodEdge hk (i₀ + ((blockStart sizes r₁ + α : ℕ) : ZMod k)) v))).symm

private lemma listBlockIdx_cons_eq (s : ℕ) (rest : List ℕ) (t : ℕ) :
    listBlockIdx (s :: rest) t = if t < s then 0 else listBlockIdx rest (t - s) + 1 := rfl

private lemma listBlockIdx_head_shift_eq_iff {a c : ℕ} (ha : 2 ≤ a) (hc : 1 ≤ c)
    (tail : List ℕ) {x y : ℕ} (hxy : x ≠ y) :
    ((listBlockIdx (a :: c :: tail) x = listBlockIdx (a :: c :: tail) y ∧
        listBlockIdx ((a - 1) :: (c + 1) :: tail) x ≠
          listBlockIdx ((a - 1) :: (c + 1) :: tail) y) ↔
      ((x = a - 1 ∧ y < a - 1) ∨ (y = a - 1 ∧ x < a - 1))) ∧
    ((listBlockIdx (a :: c :: tail) x ≠ listBlockIdx (a :: c :: tail) y ∧
        listBlockIdx ((a - 1) :: (c + 1) :: tail) x =
          listBlockIdx ((a - 1) :: (c + 1) :: tail) y) ↔
      ((x = a - 1 ∧ a ≤ y ∧ y < a + c) ∨ (y = a - 1 ∧ a ≤ x ∧ x < a + c))) := by
  have hidx1 : ∀ t : ℕ,
      listBlockIdx (a :: c :: tail) t =
        if t < a then 0 else if t < a + c then 1 else listBlockIdx tail (t - (a + c)) + 2 := by
    intro t
    rw [listBlockIdx_cons_eq, listBlockIdx_cons_eq]
    by_cases hta : t < a
    · simp [hta]
    · by_cases htc : t < a + c
      · have : t - a < c := by omega
        simp [hta, htc, this]
      · have : ¬ t - a < c := by omega
        have hsub : t - a - c = t - (a + c) := by omega
        simp [hta, htc, this, hsub]
  have hidx2 : ∀ t : ℕ,
      listBlockIdx ((a - 1) :: (c + 1) :: tail) t =
        if t < a - 1 then 0
        else if t < a + c then 1 else listBlockIdx tail (t - (a + c)) + 2 := by
    intro t
    rw [listBlockIdx_cons_eq, listBlockIdx_cons_eq]
    by_cases hta : t < a - 1
    · simp [hta]
    · by_cases htc : t < a + c
      · have : t - (a - 1) < c + 1 := by omega
        simp [hta, htc, this]
      · have : ¬ t - (a - 1) < c + 1 := by omega
        have hsub : t - (a - 1) - (c + 1) = t - (a + c) := by omega
        simp [hta, htc, this, hsub]
  rw [hidx1 x, hidx1 y, hidx2 x, hidx2 y]
  have split_val : ∀ z : ℕ,
      z < a - 1 ∨ z = a - 1 ∨ (a ≤ z ∧ z < a + c) ∨ a + c ≤ z := fun z ↦ by omega
  rcases split_val x with hx1 | rfl | ⟨hxa, hxc⟩ | hxc <;>
    rcases split_val y with hy1 | rfl | ⟨hya, hyc⟩ | hyc
  · have : x < a ∧ y < a ∧ x < a + c ∧ y < a + c ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hx1, hy1, this]
  · have : x < a ∧ a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧ ¬ a ≤ x := by omega
    simp [hx1, this]
  · have : x < a ∧ ¬ y < a ∧ ¬ y < a - 1 ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hx1, hyc, this]
  · have : x < a ∧ ¬ y < a ∧ ¬ y < a - 1 ∧ ¬ y < a + c ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hx1, this]
  · have : y < a ∧ a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧ ¬ a ≤ y := by omega
    simp [hy1, this]
  · exact absurd rfl hxy
  · have : a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧ ¬ y < a ∧ ¬ y < a - 1 := by omega
    simp [hyc, hya, this]
  · have : a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧
        ¬ y < a ∧ ¬ y < a - 1 ∧ ¬ y < a + c := by omega
    simp [this]
  · have : y < a ∧ ¬ x < a ∧ ¬ x < a - 1 ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hy1, hxc, this]
  · have : a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧ ¬ x < a ∧ ¬ x < a - 1 := by omega
    simp [hxc, hxa, this]
  · have : ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ y < a ∧ ¬ y < a - 1 ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hxc, hyc, this]
  · have : ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ y < a ∧ ¬ y < a - 1 ∧ ¬ y < a + c ∧
        x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hxc, this]
  · have : y < a ∧ ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ x < a + c ∧ x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hy1, this]
  · have : a - 1 < a ∧ ¬ a - 1 < a - 1 ∧ a - 1 < a + c ∧
        ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ x < a + c := by omega
    simp [this]
  · have : ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ x < a + c ∧ ¬ y < a ∧ ¬ y < a - 1 ∧
        x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [hyc, this]
  · have : ¬ x < a ∧ ¬ x < a - 1 ∧ ¬ x < a + c ∧ ¬ y < a ∧ ¬ y < a - 1 ∧ ¬ y < a + c ∧
        x ≠ a - 1 ∧ y ≠ a - 1 := by omega
    simp [this]

private lemma dotProduct_cyclicPartition_head_shift {k : ℕ} (hk : 2 ≤ k) (i₀ : ZMod k)
    {a c : ℕ} (ha : 2 ≤ a) (hc : 1 ≤ c) (tail : List ℕ)
    (hsum : (a :: c :: tail).sum = k) (b : CompleteEdge k → ℝ) :
    b ⬝ᵥ (partitionVec (cyclicPartition hk i₀ (a :: c :: tail)) -
        partitionVec (cyclicPartition hk i₀ ((a - 1) :: (c + 1) :: tail))) =
      (∑ t ∈ Finset.range (a - 1),
        b (zmodEdge hk (i₀ + (t : ZMod k)) (i₀ + ((a - 1 : ℕ) : ZMod k)))) -
      (∑ t ∈ Finset.range c,
        b (zmodEdge hk (i₀ + ((a - 1 : ℕ) : ZMod k)) (i₀ + ((a + t : ℕ) : ZMod k)))) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  have hk_sum : a + c ≤ k := by simp only [List.sum_cons] at hsum; omega
  let x₀ : ZMod k := i₀ + ((a - 1 : ℕ) : ZMod k)
  let f₁ : ℕ → CompleteEdge k := fun t ↦ zmodEdge hk (i₀ + (t : ZMod k)) x₀
  let f₂ : ℕ → CompleteEdge k := fun t ↦ zmodEdge hk x₀ (i₀ + ((a + t : ℕ) : ZMod k))
  let S₁ : Finset (CompleteEdge k) := (Finset.range (a - 1)).image f₁
  let S₂ : Finset (CompleteEdge k) := (Finset.range c).image f₂
  have hne₁ : ∀ t ∈ Finset.range (a - 1), i₀ + (t : ZMod k) ≠ x₀ := by
    intro t ht heq
    rw [Finset.mem_range] at ht
    have hval := congrArg ZMod.val (add_left_cancel heq)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hne₂ : ∀ t ∈ Finset.range c, x₀ ≠ i₀ + ((a + t : ℕ) : ZMod k) := by
    intro t ht heq
    rw [Finset.mem_range] at ht
    have hval := congrArg ZMod.val (add_left_cancel heq)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hinj₁ : Set.InjOn f₁ (Finset.range (a - 1) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    dsimp only [f₁] at heq
    rw [zmodEdge_of_ne hk (hne₁ t₁ (Finset.mem_range.mpr ht₁)),
      zmodEdge_of_ne hk (hne₁ t₂ (Finset.mem_range.mpr ht₂)), edgePair_eq_iff] at heq
    rcases heq with ⟨ht, _⟩ | ⟨ht, _⟩
    · exact injOn_add_natCast_range (le_refl k) i₀ (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) ((zmodFin hk).injective ht)
    · exfalso
      have hne := hne₁ t₁ (Finset.mem_range.mpr ht₁)
      exact hne ((zmodFin hk).injective ht)
  have hinj₂ : Set.InjOn f₂ (Finset.range c : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    dsimp only [f₂] at heq
    rw [zmodEdge_of_ne hk (hne₂ t₁ (Finset.mem_range.mpr ht₁)),
      zmodEdge_of_ne hk (hne₂ t₂ (Finset.mem_range.mpr ht₂)), edgePair_eq_iff] at heq
    rcases heq with ⟨_, ht⟩ | ⟨ht, _⟩
    · have := injOn_add_natCast_range (le_refl k) i₀ (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) ((zmodFin hk).injective ht)
      omega
    · exfalso
      exact hne₂ t₂ (Finset.mem_range.mpr ht₂) ((zmodFin hk).injective ht)
  have hmem₁ : ∀ {u v : Fin k} (huv : u ≠ v),
      edgePair u v huv ∈ S₁ ↔
        (cyclicOffset hk i₀ u = a - 1 ∧ cyclicOffset hk i₀ v < a - 1) ∨
          (cyclicOffset hk i₀ v = a - 1 ∧ cyclicOffset hk i₀ u < a - 1) := by
    intro u v huv
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, heq⟩
      dsimp only [f₁] at heq
      rw [zmodEdge_of_ne hk (hne₁ t ht), edgePair_eq_iff] at heq
      rw [Finset.mem_range] at ht
      rcases heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · right
        have hu'' := congrArg (cyclicOffset hk i₀) hu'.symm
        have hv'' := congrArg (cyclicOffset hk i₀) hv'.symm
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hu''
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hv''
        exact ⟨hv'', hu''.symm ▸ ht⟩
      · left
        have hu'' := congrArg (cyclicOffset hk i₀) hu'.symm
        have hv'' := congrArg (cyclicOffset hk i₀) hv'.symm
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hv''
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hu''
        exact ⟨hv'', hu''.symm ▸ ht⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · refine ⟨cyclicOffset hk i₀ v, Finset.mem_range.mpr hv, ?_⟩
        dsimp only [f₁]
        rw [zmodEdge_of_ne hk (hne₁ _ (Finset.mem_range.mpr hv)), edgePair_eq_iff]
        right
        refine ⟨?_, ?_⟩
        · apply (zmodFin hk).symm.injective
          rw [zmodFin_symm_apply_self, add_natCast_cyclicOffset]
        · apply (zmodFin hk).symm.injective
          dsimp only [x₀]
          rw [zmodFin_symm_apply_self, ← hu, add_natCast_cyclicOffset]
      · refine ⟨cyclicOffset hk i₀ u, Finset.mem_range.mpr hu, ?_⟩
        dsimp only [f₁]
        rw [zmodEdge_of_ne hk (hne₁ _ (Finset.mem_range.mpr hu)), edgePair_eq_iff]
        left
        refine ⟨?_, ?_⟩
        · apply (zmodFin hk).symm.injective
          rw [zmodFin_symm_apply_self, add_natCast_cyclicOffset]
        · apply (zmodFin hk).symm.injective
          dsimp only [x₀]
          rw [zmodFin_symm_apply_self, ← hv, add_natCast_cyclicOffset]
  have hmem₂ : ∀ {u v : Fin k} (huv : u ≠ v),
      edgePair u v huv ∈ S₂ ↔
        (cyclicOffset hk i₀ u = a - 1 ∧ a ≤ cyclicOffset hk i₀ v ∧
          cyclicOffset hk i₀ v < a + c) ∨
        (cyclicOffset hk i₀ v = a - 1 ∧ a ≤ cyclicOffset hk i₀ u ∧
          cyclicOffset hk i₀ u < a + c) := by
    intro u v huv
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, heq⟩
      dsimp only [f₂] at heq
      rw [zmodEdge_of_ne hk (hne₂ t ht), edgePair_eq_iff] at heq
      rw [Finset.mem_range] at ht
      rcases heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · left
        have hu'' := congrArg (cyclicOffset hk i₀) hu'.symm
        have hv'' := congrArg (cyclicOffset hk i₀) hv'.symm
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hu''
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hv''
        exact ⟨hu'', by omega, by omega⟩
      · right
        have hu'' := congrArg (cyclicOffset hk i₀) hu'.symm
        have hv'' := congrArg (cyclicOffset hk i₀) hv'.symm
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hu''
        rw [cyclicOffset_add_natCast hk i₀ (by omega)] at hv''
        exact ⟨hu'', by omega, by omega⟩
    · rintro (⟨hu, hlo, hhi⟩ | ⟨hv, hlo, hhi⟩)
      · refine ⟨cyclicOffset hk i₀ v - a, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [f₂]
        rw [zmodEdge_of_ne hk (hne₂ _ (Finset.mem_range.mpr (by omega))), edgePair_eq_iff]
        left
        refine ⟨?_, ?_⟩
        · apply (zmodFin hk).symm.injective
          dsimp only [x₀]
          rw [zmodFin_symm_apply_self, ← hu, add_natCast_cyclicOffset]
        · apply (zmodFin hk).symm.injective
          rw [zmodFin_symm_apply_self, Nat.add_sub_cancel' hlo, add_natCast_cyclicOffset]
      · refine ⟨cyclicOffset hk i₀ u - a, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [f₂]
        rw [zmodEdge_of_ne hk (hne₂ _ (Finset.mem_range.mpr (by omega))), edgePair_eq_iff]
        right
        refine ⟨?_, ?_⟩
        · apply (zmodFin hk).symm.injective
          dsimp only [x₀]
          rw [zmodFin_symm_apply_self, ← hv, add_natCast_cyclicOffset]
        · apply (zmodFin hk).symm.injective
          rw [zmodFin_symm_apply_self, Nat.add_sub_cancel' hlo, add_natCast_cyclicOffset]
  have hcoord : ∀ e : CompleteEdge k,
      (partitionVec (cyclicPartition hk i₀ (a :: c :: tail)) -
        partitionVec (cyclicPartition hk i₀ ((a - 1) :: (c + 1) :: tail))) e =
        (if e ∈ S₁ then (1 : ℝ) else 0) - (if e ∈ S₂ then (1 : ℝ) else 0) := by
    intro e
    induction e using CompleteEdge.ind with
    | h u v huv =>
      have hne_off : cyclicOffset hk i₀ u ≠ cyclicOffset hk i₀ v := by
        intro h
        apply huv
        apply (zmodFin hk).symm.injective
        rw [← add_natCast_cyclicOffset hk i₀ u, ← add_natCast_cyclicOffset hk i₀ v, h]
      have hiff := listBlockIdx_head_shift_eq_iff ha hc tail hne_off
      simp_rw [Pi.sub_apply, partitionVec_edgePair, inSamePart_cyclicPartition,
        hmem₁ huv, hmem₂ huv]
      by_cases h1 : listBlockIdx (a :: c :: tail) (cyclicOffset hk i₀ u) =
          listBlockIdx (a :: c :: tail) (cyclicOffset hk i₀ v) <;>
        by_cases h2 : listBlockIdx ((a - 1) :: (c + 1) :: tail) (cyclicOffset hk i₀ u) =
          listBlockIdx ((a - 1) :: (c + 1) :: tail) (cyclicOffset hk i₀ v)
      · have hn1 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ cyclicOffset hk i₀ v < a - 1) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ cyclicOffset hk i₀ u < a - 1)) :=
          fun h ↦ (hiff.1.mpr h).2 h2
        have hn2 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ a ≤ cyclicOffset hk i₀ v ∧
              cyclicOffset hk i₀ v < a + c) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ a ≤ cyclicOffset hk i₀ u ∧
              cyclicOffset hk i₀ u < a + c)) :=
          fun h ↦ (hiff.2.mpr h).1 h1
        simp [h1, h2, hn1, hn2]
      · have hp1 := hiff.1.mp ⟨h1, h2⟩
        have hn2 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ a ≤ cyclicOffset hk i₀ v ∧
              cyclicOffset hk i₀ v < a + c) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ a ≤ cyclicOffset hk i₀ u ∧
              cyclicOffset hk i₀ u < a + c)) :=
          fun h ↦ (hiff.2.mpr h).1 h1
        simp [h1, h2, hp1, hn2]
      · have hn1 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ cyclicOffset hk i₀ v < a - 1) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ cyclicOffset hk i₀ u < a - 1)) :=
          fun h ↦ h1 (hiff.1.mpr h).1
        have hp2 := hiff.2.mp ⟨h1, h2⟩
        simp [h1, h2, hn1, hp2]
      · have hn1 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ cyclicOffset hk i₀ v < a - 1) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ cyclicOffset hk i₀ u < a - 1)) :=
          fun h ↦ h1 (hiff.1.mpr h).1
        have hn2 : ¬ ((cyclicOffset hk i₀ u = a - 1 ∧ a ≤ cyclicOffset hk i₀ v ∧
              cyclicOffset hk i₀ v < a + c) ∨
            (cyclicOffset hk i₀ v = a - 1 ∧ a ≤ cyclicOffset hk i₀ u ∧
              cyclicOffset hk i₀ u < a + c)) :=
          fun h ↦ h2 (hiff.2.mpr h).2
        simp [h1, h2, hn1, hn2]
  simp_rw [dotProduct, hcoord, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_image hinj₁, Finset.sum_image hinj₂]

end Helpers

/-! ### 2. Vanishing of short chords $b_{\{i, i+p\}} = 0$ for $2 \le p \le q - 1$ -/

section ShortChords

/-- Short chords vanish: for $2 \le q$, $2q \le k$, $k \equiv 1 \pmod q$, and $2 \le p \le q - 1$,
we have $b_{\{i, i+p\}} = 0$ for all $i \in \mathbb{Z}_k$. -/
theorem b_short_chord_eq_zero {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk_mod : k % q = 1) {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) {p : ℕ} (hp2 : 2 ≤ p) (hpq : p ≤ q - 1)
    (hp0 : (p : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    b (chordEdge (by omega : 2 ≤ k) i (p : ZMod k) hp0) = 0 := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  obtain ⟨m, hk_eq, hm2, hL⟩ := mod_one_div_decomp hq2 hqk hk_mod
  let tail := List.replicate (m - 2) q ++ [q - 1]
  let s₁ := (p + 1) :: (q - p + 1) :: tail
  let s₂ := p :: (q - p + 2) :: tail
  let tail' := List.replicate (m - 2) q ++ [q]
  let s₃ := p :: (q - p + 1) :: tail'
  let s₄ := (p - 1) :: (q - p + 2) :: tail'
  have htail_sum : tail.sum = (m - 2) * q + (q - 1) := by
    simp [tail, smul_eq_mul]
  have htail'_sum : tail'.sum = (m - 2) * q + q := by
    simp [tail', smul_eq_mul]
  have hm2_mul : (m - 2) * q + 2 * q = m * q := by
    calc (m - 2) * q + 2 * q = (m - 2 + 2) * q := by ring
      _ = m * q := by rw [Nat.sub_add_cancel hm2]
  have hsum1 : s₁.sum = k := by
    simp only [s₁, List.sum_cons, htail_sum]; omega
  have hsum2 : s₂.sum = k := by
    simp only [s₂, List.sum_cons, htail_sum]; omega
  have hsum3 : s₃.sum = k := by
    simp only [s₃, List.sum_cons, htail'_sum]; omega
  have hsum4 : s₄.sum = k := by
    simp only [s₄, List.sum_cons, htail'_sum]; omega
  have htail_pos : ∀ s ∈ tail, 1 ≤ s := by
    intro s hs
    simp only [tail, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨_, rfl⟩ | rfl <;> omega
  have htail_le : ∀ s ∈ tail, s ≤ q := by
    intro s hs
    simp only [tail, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨_, rfl⟩ | rfl <;> omega
  have htail'_pos : ∀ s ∈ tail', 1 ≤ s := by
    intro s hs
    simp only [tail', List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨_, rfl⟩ | rfl <;> omega
  have htail'_le : ∀ s ∈ tail', s ≤ q := by
    intro s hs
    simp only [tail', List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨_, rfl⟩ | rfl <;> omega
  have hpos1 : ∀ s ∈ s₁, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_pos s hs]
  have hle1 : ∀ s ∈ s₁, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_le s hs]
  have hpos2 : ∀ s ∈ s₂, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_pos s hs]
  have hle2 : ∀ s ∈ s₂, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_le s hs]
  have hpos3 : ∀ s ∈ s₃, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail'_pos s hs]
  have hle3 : ∀ s ∈ s₃, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail'_le s hs]
  have hpos4 : ∀ s ∈ s₄, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail'_pos s hs]
  have hle4 : ∀ s ∈ s₄, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail'_le s hs]
  have hlen1 : s₁.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [hL]; simp [s₁, tail]; omega
  have hlen2 : s₂.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [hL]; simp [s₂, tail]; omega
  have hlen3 : s₃.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [hL]; simp [s₃, tail']; omega
  have hlen4 : s₄.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [hL]; simp [s₄, tail']; omega
  have heq1 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i hsum1 hpos1 hle1 hlen1)
  have heq2 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i hsum2 hpos2 hle2 hlen2)
  have heq3 :=
    hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk (i + 1) hsum3 hpos3 hle3 hlen3)
  have heq4 :=
    hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk (i + 1) hsum4 hpos4 hle4 hlen4)
  have hs12 := dotProduct_cyclicPartition_head_shift hk i (by omega : 2 ≤ p + 1)
    (by omega : 1 ≤ q - p + 1) tail hsum1 b
  have hs34 := dotProduct_cyclicPartition_head_shift hk (i + 1) (by omega : 2 ≤ p)
    (by omega : 1 ≤ q - p + 1) tail' hsum3 b
  change b ⬝ᵥ (partitionVec (cyclicPartition hk i s₁) -
    partitionVec (cyclicPartition hk i s₂)) = _ at hs12
  change b ⬝ᵥ (partitionVec (cyclicPartition hk (i + 1) s₃) -
    partitionVec (cyclicPartition hk (i + 1) s₄)) = _ at hs34
  rw [dotProduct_sub, heq1, heq2, sub_self] at hs12
  rw [dotProduct_sub, heq3, heq4, sub_self] at hs34
  have hp_sub : p + 1 - 1 = p := by omega
  have hsum_left :
      (∑ t ∈ Finset.range (p + 1 - 1),
        b (zmodEdge hk (i + (t : ZMod k)) (i + ((p + 1 - 1 : ℕ) : ZMod k)))) =
      b (chordEdge hk i (p : ZMod k) hp0) +
        ∑ t ∈ Finset.range (p - 1),
          b (zmodEdge hk (i + 1 + (t : ZMod k)) (i + 1 + ((p - 1 : ℕ) : ZMod k))) := by
    conv_lhs =>
      rw [hp_sub, ← Nat.sub_add_cancel (by omega : 1 ≤ p), Finset.sum_range_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have h0 : zmodEdge hk (i + ((0 : ℕ) : ZMod k)) (i + (p : ZMod k)) =
        chordEdge hk i (p : ZMod k) hp0 := by
      rw [Nat.cast_zero, add_zero, zmodEdge_add]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : i + ((t + 1 : ℕ) : ZMod k) = i + 1 + (t : ZMod k) := by push_cast; ring
    have h2 : i + (p : ZMod k) = i + 1 + ((p - 1 : ℕ) : ZMod k) := by
      have hp' : p = 1 + (p - 1) := by omega
      nth_rw 1 [hp']
      push_cast
      ring
    rw [h1, h2]
  have hsum_right :
      (∑ t ∈ Finset.range (q - p + 1),
        b (zmodEdge hk (i + ((p + 1 - 1 : ℕ) : ZMod k)) (i + ((p + 1 + t : ℕ) : ZMod k)))) =
      ∑ t ∈ Finset.range (q - p + 1),
        b (zmodEdge hk (i + 1 + ((p - 1 : ℕ) : ZMod k)) (i + 1 + ((p + t : ℕ) : ZMod k))) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : i + ((p + 1 - 1 : ℕ) : ZMod k) = i + 1 + ((p - 1 : ℕ) : ZMod k) := by
      have hp' : p + 1 - 1 = 1 + (p - 1) := by omega
      rw [hp']
      push_cast
      ring
    have h2 : i + ((p + 1 + t : ℕ) : ZMod k) = i + 1 + ((p + t : ℕ) : ZMod k) := by
      push_cast; ring
    rw [h1, h2]
  rw [hsum_left, hsum_right] at hs12
  linarith

end ShortChords

/-! ### 3. Cycle edges $b_{\{i, i+1\}} = \lambda$ and $q$-chords $b_{\{i, i+q\}} = -\lambda$ -/

section CycleAndQChords

/-- Adjacent cycle edges have equal coefficients: $b_{\{i, i+1\}} = b_{\{i+1, i+2\}}$. -/
private lemma b_cycleEdge_succ {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) (hk_mod : k % q = 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) :
    b (cycleEdge (by omega : 2 ≤ k) i) = b (cycleEdge (by omega : 2 ≤ k) (i + 1)) := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  obtain ⟨m, hk_eq, hm2, hL⟩ := mod_one_div_decomp hq2 hqk hk_mod
  let tail := List.replicate (m - 1) q
  let s₁ := 2 :: (q - 1) :: tail
  let s₂ := 1 :: q :: tail
  have htail_sum : tail.sum = (m - 1) * q := by simp [tail, smul_eq_mul]
  have hm1_mul : (m - 1) * q + q = m * q := by
    calc (m - 1) * q + q = (m - 1 + 1) * q := by ring
      _ = m * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hsum1 : s₁.sum = k := by simp only [s₁, List.sum_cons, htail_sum]; omega
  have hsum2 : s₂.sum = k := by simp only [s₂, List.sum_cons, htail_sum]; omega
  have htail_pos : ∀ s ∈ tail, 1 ≤ s := fun s hs ↦ by
    simp only [tail, List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; omega
  have htail_le : ∀ s ∈ tail, s ≤ q := fun s hs ↦ by
    simp only [tail, List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; omega
  have hpos1 : ∀ s ∈ s₁, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_pos s hs]
  have hle1 : ∀ s ∈ s₁, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_le s hs]
  have hpos2 : ∀ s ∈ s₂, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_pos s hs]
  have hle2 : ∀ s ∈ s₂, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_le s hs]
  have hlen1 : s₁.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by rw [hL]; simp [s₁, tail]; omega
  have hlen2 : s₂.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by rw [hL]; simp [s₂, tail]; omega
  have heq1 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i hsum1 hpos1 hle1 hlen1)
  have heq2 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i hsum2 hpos2 hle2 hlen2)
  have hshift := dotProduct_cyclicPartition_head_shift hk i (by omega : 2 ≤ 2)
    (by omega : 1 ≤ q - 1) tail hsum1 b
  have hs2_eq : ((2 - 1) :: (q - 1 + 1) :: tail) = s₂ := by
    have hq_sub : q - 1 + 1 = q := by omega
    simp [s₂, hq_sub]
  rw [hs2_eq] at hshift
  change b ⬝ᵥ (partitionVec (cyclicPartition hk i s₁) -
    partitionVec (cyclicPartition hk i s₂)) = _ at hshift
  rw [dotProduct_sub, heq1, heq2, sub_self] at hshift
  have hfirst :
      (∑ t ∈ Finset.range (2 - 1),
        b (zmodEdge hk (i + (t : ZMod k)) (i + ((2 - 1 : ℕ) : ZMod k)))) =
      b (cycleEdge hk i) := by
    simp only [Nat.reduceSub, Finset.sum_range_one, Nat.cast_zero, add_zero,
      Nat.cast_one, zmodEdge_add hk i 1 (one_ne_zero_zmod hk), chordEdge_one]
  have hsecond :
      (∑ t ∈ Finset.range (q - 1),
        b (zmodEdge hk (i + ((2 - 1 : ℕ) : ZMod k)) (i + ((2 + t : ℕ) : ZMod k)))) =
      b (cycleEdge hk (i + 1)) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ q - 1), Finset.sum_range_succ']
    have h0 : b (zmodEdge hk (i + ((2 - 1 : ℕ) : ZMod k)) (i + ((2 + 0 : ℕ) : ZMod k))) =
        b (cycleEdge hk (i + 1)) := by
      have ha1 : i + ((2 - 1 : ℕ) : ZMod k) = i + 1 := by norm_num
      have ha2 : i + ((2 + 0 : ℕ) : ZMod k) = (i + 1) + 1 := by push_cast; ring
      rw [ha1, ha2, zmodEdge_add hk (i + 1) 1 (one_ne_zero_zmod hk), chordEdge_one]
    have hzero :
        (∑ t ∈ Finset.range (q - 1 - 1),
          b (zmodEdge hk (i + ((2 - 1 : ℕ) : ZMod k)) (i + ((2 + (t + 1) : ℕ) : ZMod k)))) =
        0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have h1 : i + ((2 - 1 : ℕ) : ZMod k) = i + 1 := by norm_num
      have h2 : i + ((2 + (t + 1) : ℕ) : ZMod k) = (i + 1) + ((t + 2 : ℕ) : ZMod k) := by
        push_cast; ring
      have hp0 : ((t + 2 : ℕ) : ZMod k) ≠ 0 :=
        natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      rw [h1, h2, zmodEdge_add hk (i + 1) ((t + 2 : ℕ) : ZMod k) hp0]
      exact b_short_chord_eq_zero hq2 hqk hk_mod hb_eq (i + 1) (by omega) (by omega) hp0
    rw [hzero, zero_add, h0]
  rw [hfirst, hsecond] at hshift
  linarith

/-- For $2 \le q$, $2q \le k$, and $k \equiv 1 \pmod q$, there exists $\lambda \in \mathbb{R}$
such that $b_{\{i, i+1\}} = \lambda$ and $b_{\{i, i+q\}} = -\lambda$ for all
$i \in \mathbb{Z}_k$. -/
theorem b_cycleEdge_eq_and_qChord_eq_neg {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk_mod : k % q = 1) {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β) :
    ∃ lam : ℝ, ∀ i : ZMod k,
      b (cycleEdge (by omega : 2 ≤ k) i) = lam ∧
      b (chordEdge (by omega : 2 ≤ k) i (q : ZMod k) (q_ne_zero_zmod hq2 hqk)) = -lam := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let lam := b (cycleEdge hk 0)
  have hcyc : ∀ i : ZMod k, b (cycleEdge hk i) = lam := by
    have hnat : ∀ n : ℕ, b (cycleEdge hk (n : ZMod k)) = lam := fun n ↦ by
      induction n with
      | zero => simp [lam]
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, ← b_cycleEdge_succ hq2 hqk hk_mod hb_eq (n : ZMod k)]
        exact ih
    intro i
    rw [← ZMod.natCast_zmod_val i]
    exact hnat i.val
  refine ⟨lam, fun i ↦ ⟨hcyc i, ?_⟩⟩
  obtain ⟨m, hk_eq, hm2, hL⟩ := mod_one_div_decomp hq2 hqk hk_mod
  let tail := List.replicate (m - 1) q
  let s₁ := (q + 1) :: tail
  let s₂ := 1 :: q :: tail
  have htail_sum : tail.sum = (m - 1) * q := by simp [tail, smul_eq_mul]
  have hm1_mul : (m - 1) * q + q = m * q := by
    calc (m - 1) * q + q = (m - 1 + 1) * q := by ring
      _ = m * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hsum2 : s₂.sum = k := by simp only [s₂, List.sum_cons, htail_sum]; omega
  have htail_pos : ∀ s ∈ tail, 1 ≤ s := fun s hs ↦ by
    simp only [tail, List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; omega
  have htail_le : ∀ s ∈ tail, s ≤ q := fun s hs ↦ by
    simp only [tail, List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; omega
  have hpos2 : ∀ s ∈ s₂, 1 ≤ s := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_pos s hs]
  have hle2 : ∀ s ∈ s₂, s ≤ q := fun s hs ↦ by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · rcases List.mem_cons.mp hs with rfl | hs <;> [omega; exact htail_le s hs]
  have hlen2 : s₂.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by rw [hL]; simp [s₂, tail]; omega
  have heq1 := hb_eq _ (qChordedCycle_dotProduct_oneLong hq2 hm2 hk_eq i)
  have heq2 := hb_eq _ (qChordedCycle_dotProduct_cyclicPartition hq2 hqk i hsum2 hpos2 hle2 hlen2)
  have hmerge_eq : cyclicPartition hk i s₁ = mergedCyclicPartition hk i s₂ 0 1 := by
    apply partitionVec_injective
    ext e
    induction e using CompleteEdge.ind with
    | h u v huv =>
      have hidx_s2 : ∀ t : ℕ, listBlockIdx s₂ t =
          if t < 1 then 0 else if t < q + 1 then 1 else listBlockIdx tail (t - (q + 1)) + 2 := by
        intro t
        dsimp only [s₂]
        rw [listBlockIdx_cons_eq, listBlockIdx_cons_eq]
        by_cases ht1 : t < 1
        · simp [ht1]
        · by_cases htq : t < q + 1
          · have : t - 1 < q := by omega
            simp [ht1, htq, this]
          · have : ¬ t - 1 < q := by omega
            have hsub : t - 1 - q = t - (q + 1) := by omega
            simp [ht1, htq, this, hsub]
      have hidx_s1 : ∀ t : ℕ, listBlockIdx s₁ t =
          if t < q + 1 then 0 else listBlockIdx tail (t - (q + 1)) + 1 :=
        fun t ↦ listBlockIdx_cons_eq (q + 1) tail t
      simp_rw [partitionVec_edgePair, inSamePart_cyclicPartition,
        inSamePart_mergedCyclicPartition, mergeBlockIdx_eq_iff (by omega : 0 < 1),
        hidx_s1, hidx_s2]
      by_cases huq : cyclicOffset hk i u < q + 1 <;>
        by_cases hvq : cyclicOffset hk i v < q + 1
      · by_cases hu1 : cyclicOffset hk i u < 1 <;>
          by_cases hv1 : cyclicOffset hk i v < 1 <;> simp [hu1, huq, hv1, hvq]
      · have hnv1 : ¬ cyclicOffset hk i v < 1 := by omega
        by_cases hu1 : cyclicOffset hk i u < 1 <;> simp [hu1, huq, hnv1, hvq]
      · have hnu1 : ¬ cyclicOffset hk i u < 1 := by omega
        by_cases hv1 : cyclicOffset hk i v < 1 <;> simp [hnu1, huq, hv1, hvq]
      · have hnu1 : ¬ cyclicOffset hk i u < 1 := by omega
        have hnv1 : ¬ cyclicOffset hk i v < 1 := by omega
        simp [hnu1, huq, hnv1, hvq]
  have hsub := dotProduct_mergedCyclicPartition_sub hk i hsum2 (by omega : 0 < 1)
    (by simp [s₂]) b
  rw [← hmerge_eq, dotProduct_sub] at hsub
  change _ - _ = _ at hsub
  rw [heq1, heq2, sub_self] at hsub
  have hs2_len0 : 0 < s₂.length := by simp [s₂]
  have hs2_len1 : 1 < s₂.length := by simp [s₂]
  have hsum_cb :
      (∑ u ∈ cyclicBlock hk i s₂ 0, ∑ v ∈ cyclicBlock hk i s₂ 1, b (zmodEdge hk u v)) =
      b (cycleEdge hk i) + b (chordEdge hk i (q : ZMod k) hq0) := by
    rw [sum_cyclicBlock hk i hsum2 hs2_len0, Finset.sum_congr rfl fun α _ ↦
      sum_cyclicBlock hk i hsum2 hs2_len1
        (fun v ↦ b (zmodEdge hk (i + ((blockStart s₂ 0 + α : ℕ) : ZMod k)) v))]
    have hs20 : s₂[0] = 1 := rfl
    have hs21 : s₂[1] = q := rfl
    have hb0 : blockStart s₂ 0 = 0 := blockStart_zero s₂
    have hb1 : blockStart s₂ 1 = 1 := by
      rw [blockStart_cons_succ 1 (q :: tail) (Nat.zero_le _), blockStart_zero]
    rw [hs20, hs21, hb0, hb1, Finset.sum_range_one, zero_add, Nat.cast_zero, add_zero]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), Finset.sum_range_succ']
    have h0 : b (zmodEdge hk i (i + ((1 + 0 : ℕ) : ZMod k))) = b (cycleEdge hk i) := by
      rw [add_zero, Nat.cast_one, zmodEdge_add hk i 1 (one_ne_zero_zmod hk), chordEdge_one]
    rw [h0, ← Nat.sub_add_cancel (by omega : 1 ≤ q - 1), Finset.sum_range_succ]
    have hlast : b (zmodEdge hk i (i + ((1 + (q - 1 - 1 + 1) : ℕ) : ZMod k))) =
        b (chordEdge hk i (q : ZMod k) hq0) := by
      have hq' : 1 + (q - 1 - 1 + 1) = q := by omega
      rw [hq', zmodEdge_add]
    have hmid :
        (∑ x ∈ Finset.range (q - 1 - 1),
          b (zmodEdge hk i (i + ((1 + (x + 1) : ℕ) : ZMod k)))) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have h1t : 1 + (t + 1) = t + 2 := by omega
      have hp0 : ((t + 2 : ℕ) : ZMod k) ≠ 0 :=
        natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      rw [h1t, zmodEdge_add hk i ((t + 2 : ℕ) : ZMod k) hp0]
      exact b_short_chord_eq_zero hq2 hqk hk_mod hb_eq i (by omega) (by omega) hp0
    rw [hmid, zero_add, hlast]
    ring
  rw [hsum_cb] at hsub
  linarith [hcyc i]

end CycleAndQChords

/-! ### 4. Off-residue long chords for $m \ge 4$ (`\eqref{eq:construction-long-chords}`) -/

section OffResidueLongChords

private lemma blockStart_replicate_mid {s q c d : ℕ} (tail : List ℕ) :
    blockStart (List.replicate s q ++ c :: d :: tail) (s + 1) = s * q + c := by
  have hlen : (List.replicate s q).length = s := List.length_replicate
  rw [blockStart_succ _ (by simp [hlen]), blockStart_replicate_append s q (c :: d :: tail),
    List.getElem_append_right (by omega)]
  simp [hlen]

private lemma block_five_sum_eq_zero {k q m : ℕ} (hq2 : 2 ≤ q) (hm4 : 4 ≤ m) (hk_eq : k = m * q + 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by nlinarith : 2 * q ≤ k) ⬝ᵥ partitionVec P =
        qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i₀ : ZMod k) {h s c d : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m - 3)
    (hh1 : 1 ≤ h) (hhq : h ≤ q) (hc1 : 1 ≤ c) (hcq : c ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (hsum_hc : h + c + d = 2 * q + 1) :
    ∑ α ∈ Finset.range h, ∑ γ ∈ Finset.range d,
      b (zmodEdge (by nlinarith : 2 ≤ k)
        (i₀ + (α : ZMod k))
        (i₀ + ((h + s * q + c + γ : ℕ) : ZMod k))) = 0 := by
  let hk : 2 ≤ k := by nlinarith
  have hqk : 2 * q ≤ k := by nlinarith
  let mid := List.replicate s q
  let back := List.replicate (m - s - 2) q
  let T := h :: (mid ++ c :: d :: back)
  have hmid_len : mid.length = s := List.length_replicate
  have hback_len : back.length = m - s - 2 := List.length_replicate
  have hm_eq : s + (m - s - 2) + 2 = m := by omega
  have hsum : T.sum = k := by
    simp only [T, List.sum_cons, List.sum_append, mid, back, List.sum_replicate, smul_eq_mul]
    have hmul : s * q + (m - s - 2) * q + 2 * q = m * q := by
      calc s * q + (m - s - 2) * q + 2 * q = (s + (m - s - 2) + 2) * q := by ring
        _ = m * q := by rw [hm_eq]
    omega
  have hpos : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hle : ∀ x ∈ T, x ≤ q := by
    intro x hx
    simp only [T, mid, back, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hlen : T.length = Nat.ceil ((k : ℝ) / (q : ℝ)) := by
    rw [ceil_div_mul_add_one hq2 (by omega) hk_eq]
    simp only [T, List.length_cons, List.length_append, hmid_len, hback_len]
    omega
  have hs2_lt : s + 2 < T.length := by
    simp only [T, List.length_cons, List.length_append, hmid_len, hback_len]; omega
  have hT0 : T[0] = h := rfl
  have hTs2 : T[s + 2] = d := by
    dsimp only [T]
    rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
    simp [hmid_len]
  have hb0 : blockStart T 0 = 0 := blockStart_zero T
  have hbs2 : blockStart T (s + 2) = h + s * q + c := by
    dsimp only [T]
    rw [blockStart_cons_succ h _ (by simp [hmid_len]), blockStart_replicate_mid back]
    ring
  have hgap_fwd : q ≤ blockStart T (s + 2) - (blockStart T 0 + T[0]) := by
    rw [hb0, hT0, hbs2]
    have : 1 * q ≤ s * q := Nat.mul_le_mul_right q hs1
    omega
  have hgap_bwd : q ≤ k - (blockStart T (s + 2) + T[s + 2]) + blockStart T 0 := by
    rw [hb0, hTs2, hbs2]
    have hms : 1 ≤ m - s - 2 := by omega
    have hmq : 1 * q ≤ (m - s - 2) * q := Nat.mul_le_mul_right q hms
    have hmul : (m - s - 2) * q + s * q + 2 * q = m * q := by
      calc (m - s - 2) * q + s * q + 2 * q = (s + (m - s - 2) + 2) * q := by ring
        _ = m * q := by rw [hm_eq]
    omega
  have hpsi := psi_sum_range_eq_zero hq2 hqk hb_eq i₀ hsum hpos hle hlen (by omega : 0 < s + 2)
    hs2_lt hgap_fwd hgap_bwd
  simpa only [hT0, hTs2, hb0, hbs2, zero_add] using hpsi

/-- For $k = m q + 1$ with $m \ge 4$, $1 \le s \le m - 3$, and $2 \le j \le q - 1$, every
off-residue long chord coefficient $b_{\{i, i + s q + j\}}$ equals `0`. -/
theorem b_sq_add_j_eq_zero {k q m : ℕ} (hq2 : 2 ≤ q) (hm4 : 4 ≤ m) (hk_eq : k = m * q + 1)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 (by nlinarith : 2 * q ≤ k) ⬝ᵥ partitionVec P =
        qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β)
    (i : ZMod k) {s j : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m - 3) (hj2 : 2 ≤ j) (hjq : j ≤ q - 1)
    (hp0 : ((s * q + j : ℕ) : ZMod k) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt (by omega)
        (by have h1 : s + 3 ≤ m := by omega
            have h2 : j + 1 ≤ q := by omega
            nlinarith)) :
    b (chordEdge (by nlinarith : 2 ≤ k) i ((s * q + j : ℕ) : ZMod k) hp0) = 0 := by
  let hk : 2 ≤ k := by nlinarith
  let i₀ : ZMod k := i - ((q - 1 : ℕ) : ZMod k)
  have hT1 := block_five_sum_eq_zero hq2 hm4 hk_eq hb_eq i₀ hs1 hsm (h := q) (c := j - 1)
    (d := q - j + 2) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hT2 := block_five_sum_eq_zero hq2 hm4 hk_eq hb_eq i₀ hs1 hsm (h := q - 1) (c := j)
    (d := q - j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hT3 := block_five_sum_eq_zero hq2 hm4 hk_eq hb_eq i₀ hs1 hsm (h := q) (c := j)
    (d := q - j + 1) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hT4 := block_five_sum_eq_zero hq2 hm4 hk_eq hb_eq i₀ hs1 hsm (h := q - 1) (c := j + 1)
    (d := q - j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hi_eq : i₀ + ((q - 1 : ℕ) : ZMod k) = i := by
    dsimp only [i₀]; exact sub_add_cancel _ _
  have hcongr12 :
      (∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q - 1 + s * q + j + γ : ℕ) : ZMod k)))) =
      ∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk (i₀ + (α : ZMod k))
          (i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k))) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    have heq : q - 1 + s * q + j + γ = q + s * q + (j - 1) + γ := by omega
    rw [heq]
  have hcongr34 :
      (∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk (i₀ + (α : ZMod k))
          (i₀ + ((q - 1 + s * q + (j + 1) + γ : ℕ) : ZMod k)))) =
      ∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q + s * q + j + γ : ℕ) : ZMod k))) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    have heq : q - 1 + s * q + (j + 1) + γ = q + s * q + j + γ := by omega
    rw [heq]
  have hT1_split :
      (∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k)))) +
      (∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk (i₀ + ((q - 1 : ℕ) : ZMod k))
          (i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k)))) = 0 := by
    rw [← Finset.sum_range_succ (fun α ↦ ∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k))))
      (q - 1), Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact hT1
  have hT3_split :
      (∑ α ∈ Finset.range (q - 1), ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q + s * q + j + γ : ℕ) : ZMod k)))) +
      (∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk (i₀ + ((q - 1 : ℕ) : ZMod k))
          (i₀ + ((q + s * q + j + γ : ℕ) : ZMod k)))) = 0 := by
    rw [← Finset.sum_range_succ (fun α ↦ ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk (i₀ + (α : ZMod k)) (i₀ + ((q + s * q + j + γ : ℕ) : ZMod k))))
      (q - 1), Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact hT3
  rw [hcongr12] at hT2
  rw [hcongr34] at hT4
  have h12 :
      ∑ γ ∈ Finset.range (q - j + 2),
        b (zmodEdge hk i (i + ((s * q + j + γ : ℕ) : ZMod k))) = 0 := by
    have hshift :
        (∑ γ ∈ Finset.range (q - j + 2),
          b (zmodEdge hk (i₀ + ((q - 1 : ℕ) : ZMod k))
            (i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k)))) =
        ∑ γ ∈ Finset.range (q - j + 2),
          b (zmodEdge hk i (i + ((s * q + j + γ : ℕ) : ZMod k))) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have heq : i₀ + ((q + s * q + (j - 1) + γ : ℕ) : ZMod k) =
          i + ((s * q + j + γ : ℕ) : ZMod k) := by
        have hnat : q + s * q + (j - 1) + γ = (q - 1) + (s * q + j + γ) := by omega
        rw [hnat, Nat.cast_add, ← add_assoc, hi_eq]
      rw [hi_eq, heq]
    linarith
  have h34 :
      ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk i (i + ((s * q + j + 1 + γ : ℕ) : ZMod k))) = 0 := by
    have hshift :
        (∑ γ ∈ Finset.range (q - j + 1),
          b (zmodEdge hk (i₀ + ((q - 1 : ℕ) : ZMod k))
            (i₀ + ((q + s * q + j + γ : ℕ) : ZMod k)))) =
        ∑ γ ∈ Finset.range (q - j + 1),
          b (zmodEdge hk i (i + ((s * q + j + 1 + γ : ℕ) : ZMod k))) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have heq : i₀ + ((q + s * q + j + γ : ℕ) : ZMod k) =
          i + ((s * q + j + 1 + γ : ℕ) : ZMod k) := by
        have hnat : q + s * q + j + γ = (q - 1) + (s * q + j + 1 + γ) := by omega
        rw [hnat, Nat.cast_add, ← add_assoc, hi_eq]
      rw [hi_eq, heq]
    linarith
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ q - j + 2), Finset.sum_range_succ'] at h12
  have htail_eq :
      (∑ γ ∈ Finset.range (q - j + 2 - 1),
        b (zmodEdge hk i (i + ((s * q + j + (γ + 1) : ℕ) : ZMod k)))) =
      ∑ γ ∈ Finset.range (q - j + 1),
        b (zmodEdge hk i (i + ((s * q + j + 1 + γ : ℕ) : ZMod k))) := by
    have hq' : q - j + 2 - 1 = q - j + 1 := by omega
    rw [hq']
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have heq : s * q + j + (γ + 1) = s * q + j + 1 + γ := by omega
    rw [heq]
  rw [htail_eq, h34, zero_add, add_zero, zmodEdge_add hk i ((s * q + j : ℕ) : ZMod k) hp0] at h12
  exact h12

end OffResidueLongChords

end Papers.arxiv_2411_03407
