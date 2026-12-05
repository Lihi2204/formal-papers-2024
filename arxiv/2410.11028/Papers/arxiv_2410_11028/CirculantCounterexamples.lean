module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_11028.ConnectedCayleyGraphs

/-!
# Circulant Counterexamples and Surface Quadrangulation Consequences

This module formalizes Sections 5.4 and 5.5 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`):

* **Circulant counterexample family `X_n = Cay(ℤ/nℤ, {±1, ±2})`**: for `n ≥ 9`, `X_n` is connected
  and non-bipartite, has chromatic number `3` if `3 ∣ n` and `4` otherwise, while
  `π₁(X_n, v₀) ≃* Multiplicative (ℤ × ℤ)` for all `n ≥ 9`, demonstrating both that the converse of
  the discrete `π₁` torsion obstruction fails and that `π₁(X)` does not determine `χ(X)`.
* **Surface quadrangulation consequences**: combinatorial Youngs' theorem (`π₁(Q, v₀) ≅ ℤ/2ℤ`
  implies `χ(Q) ≠ 3`) and non-existence of abelian Cayley graph structures on graphs with
  non-commutative discrete fundamental group.

## Main declarations

* `Papers.arxiv_2410_11028.circulantOneTwoGraph`:
  `addCayley ({1, -1, 2, -2} : Set (ZMod n))`.
* `Papers.arxiv_2410_11028.chromaticNumber_circulantOneTwoGraph`:
  `χ(Cay(ℤ/nℤ, {±1, ±2})) = if 3 ∣ n then 3 else 4` for `n ≥ 9`.
* `Papers.arxiv_2410_11028.discreteFundamentalGroupCirculantOneTwoMulEquiv`:
  `π₁(Cay(ℤ/nℤ, {±1, ±2}), v₀) ≃* Multiplicative (ℤ × ℤ)` for `n ≥ 9`.
* `Papers.arxiv_2410_11028.exists_connected_nonBipartite_same_pi1_diff_chromaticNumber`:
  explicit pair (`X_9`, `X_{10}`) with `π₁ ≅ ℤ × ℤ` and `χ(X_9) = 3 ≠ 4 = χ(X_{10})`.
* `Papers.arxiv_2410_11028.chromaticNumber_ne_three_of_discreteFundamentalGroup_zmod_two`:
  combinatorial Youngs obstruction (`π₁(Q, v₀) ≃* Multiplicative (ZMod 2) → χ(Q) ≠ 3`).
* `Papers.arxiv_2410_11028.not_nonempty_iso_addCayley_of_not_mul_comm_discreteFundamentalGroup`:
  non-commutative `π₁(Q, v₀)` obstructs isomorphism to any abelian Cayley graph.

## Source correspondence

* Section 5.4 counterexamples (`revision-to-main.tex:499`):
  `circulantOneTwoGraph`, `connected_circulantOneTwoGraph`,
  `not_isBipartite_circulantOneTwoGraph`, `chromaticNumber_circulantOneTwoGraph`,
  `discreteFundamentalGroupCirculantOneTwoMulEquiv`,
  `exists_connected_nonBipartite_same_pi1_diff_chromaticNumber`.
* Section 5.5 remarks (`revision-to-main.tex:509`):
  `chromaticNumber_ne_three_of_discreteFundamentalGroup_zmod_two`,
  `not_nonempty_iso_addCayley_of_not_mul_comm_discreteFundamentalGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set SimpleGraph

universe u v

namespace Papers.arxiv_2410_11028

open scoped Pointwise

/-! ### Circulant Counterexample Family `X_n = Cay(ℤ/nℤ, {±1, ±2})` (`n ≥ 9`) -/

/-- Connection set `{1, -1, 2, -2}` on `ZMod n`. -/
def circulantOneTwoSet (n : ℕ) : Set (ZMod n) := {1, -1, 2, -2}

/-- Circulant Cayley graph `addCayley ({1, -1, 2, -2} : Set (ZMod n))` on `ZMod n`. -/
def circulantOneTwoGraph (n : ℕ) : SimpleGraph (ZMod n) :=
  addCayley (circulantOneTwoSet n)

theorem circulantOneTwoSet_symm (n : ℕ) :
    circulantOneTwoSet n = -circulantOneTwoSet n := by
  ext x
  simp only [circulantOneTwoSet, mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg,
    neg_neg]
  tauto

private theorem zmod_vals_one_two {n : ℕ} (hn : 9 ≤ n) :
    (1 : ZMod n).val = 1 ∧ (-1 : ZMod n).val = n - 1 ∧
      (2 : ZMod n).val = 2 ∧ (-2 : ZMod n).val = n - 2 := by
  have hfact : Fact (1 < n) := ⟨by omega⟩
  have hne0 : NeZero n := ⟨by omega⟩
  have hv1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have hv2 : (2 : ZMod n).val = 2 := by
    change ((2 : ℕ) : ZMod n).val = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hvm1 : (-1 : ZMod n).val = n - 1 := by
    rw [ZMod.neg_val, hv1]
    simp
  have hvm2 : (-2 : ZMod n).val = n - 2 := by
    rw [ZMod.neg_val, hv2]
    have : (2 : ZMod n) ≠ 0 := fun h ↦ by
      have := congr_arg ZMod.val h
      rw [hv2, ZMod.val_zero] at this
      omega
    simp [this]
  exact ⟨hv1, hvm1, hv2, hvm2⟩

theorem zero_not_mem_circulantOneTwoSet {n : ℕ} (hn : 9 ≤ n) :
    (0 : ZMod n) ∉ circulantOneTwoSet n := by
  obtain ⟨hv1, hvm1, hv2, hvm2⟩ := zmod_vals_one_two hn
  simp only [circulantOneTwoSet, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congr_arg ZMod.val h <;>
    rw [ZMod.val_zero] at this <;> omega

/-- For every `n ≥ 9`, `circulantOneTwoGraph n` is connected. -/
theorem connected_circulantOneTwoGraph {n : ℕ} (hn : 9 ≤ n) :
    (circulantOneTwoGraph n).Connected := by
  have hfact : Fact (1 < n) := ⟨by omega⟩
  have hreach0 : ∀ k : ℕ, (circulantOneTwoGraph n).Reachable 0 (k : ZMod n) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero]
      exact Reachable.refl 0
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      rw [circulantOneTwoGraph, addCayley_adj]
      refine ⟨fun heq ↦ ?_, Or.inl ?_⟩
      · have hsub : ((k + 1 : ℕ) : ZMod n) - (k : ZMod n) = 0 := sub_eq_zero.mpr heq.symm
        push_cast at hsub
        rw [add_sub_cancel_left] at hsub
        exact one_ne_zero hsub
      · push_cast
        have hsub : -(k : ZMod n) + ((k : ZMod n) + 1) = 1 := by ring
        rw [hsub]
        simp [circulantOneTwoSet]
  have : Nonempty (ZMod n) := ⟨0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : ((ZMod.val u : ℕ) : ZMod n) = u := ZMod.natCast_zmod_val u
  have hv : ((ZMod.val v : ℕ) : ZMod n) = v := ZMod.natCast_zmod_val v
  exact (hu ▸ hreach0 u.val).symm.trans (hv ▸ hreach0 v.val)

private theorem circulantOneTwo_adj_add_one {n : ℕ} (hn : 9 ≤ n) (x : ZMod n) :
    (circulantOneTwoGraph n).Adj x (x + 1) := by
  obtain ⟨hv1, _, _, _⟩ := zmod_vals_one_two hn
  rw [circulantOneTwoGraph, addCayley_adj]
  refine ⟨fun h ↦ ?_, Or.inl ?_⟩
  · have h10 : (1 : ZMod n) = 0 := add_left_cancel (h.symm.trans (add_zero x).symm)
    have := congr_arg ZMod.val h10
    rw [hv1, ZMod.val_zero] at this
    omega
  · have hsub : -x + (x + 1) = 1 := by ring
    rw [hsub]; simp [circulantOneTwoSet]

private theorem circulantOneTwo_adj_add_two {n : ℕ} (hn : 9 ≤ n) (x : ZMod n) :
    (circulantOneTwoGraph n).Adj x (x + 2) := by
  obtain ⟨_, _, hv2, _⟩ := zmod_vals_one_two hn
  rw [circulantOneTwoGraph, addCayley_adj]
  refine ⟨fun h ↦ ?_, Or.inl ?_⟩
  · have h20 : (2 : ZMod n) = 0 := add_left_cancel (h.symm.trans (add_zero x).symm)
    have := congr_arg ZMod.val h20
    rw [hv2, ZMod.val_zero] at this
    omega
  · have hsub : -x + (x + 2) = 2 := by ring
    rw [hsub]; simp [circulantOneTwoSet]

/-- For every `n ≥ 9`, `circulantOneTwoGraph n` is non-bipartite. -/
theorem not_isBipartite_circulantOneTwoGraph {n : ℕ} (hn : 9 ≤ n) :
    ¬ (circulantOneTwoGraph n).IsBipartite := by
  rintro ⟨c⟩
  have h01 := circulantOneTwo_adj_add_one hn 0
  have h12 := circulantOneTwo_adj_add_one hn 1
  have h02 := circulantOneTwo_adj_add_two hn 0
  simp only [zero_add] at h01 h02
  have h11 : (1 : ZMod n) + 1 = 2 := by ring
  rw [h11] at h12
  have hne01 : (c 0).1 ≠ (c 1).1 := fun h ↦ c.valid h01 (Fin.ext h)
  have hne12 : (c 1).1 ≠ (c 2).1 := fun h ↦ c.valid h12 (Fin.ext h)
  have hne02 : (c 0).1 ≠ (c 2).1 := fun h ↦ c.valid h02 (Fin.ext h)
  have := (c 0).2; have := (c 1).2; have := (c 2).2
  omega

private def circulantFourColorNat (n i : ℕ) : ℕ :=
  let b := (4 - n % 4) % 4
  if i < 3 * b then i % 3 else (i - 3 * b) % 4

private def circulantFourColorVal (n i : ℕ) : Fin 4 :=
  ⟨circulantFourColorNat n i, by
    dsimp only [circulantFourColorNat]
    split_ifs <;> omega⟩

private theorem circulantFourColorVal_step_one {n i : ℕ} (hn : 9 ≤ n) :
    circulantFourColorVal n i ≠
      circulantFourColorVal n (if i + 1 = n then 0 else i + 1) := by
  intro heq
  have hval : circulantFourColorNat n i =
      circulantFourColorNat n (if i + 1 = n then 0 else i + 1) := congr_arg Fin.val heq
  dsimp only [circulantFourColorNat] at hval
  have hrem4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem4 with hr | hr | hr | hr <;> simp only [hr] at hval <;> split_ifs at hval <;> omega

private theorem circulantFourColorVal_step_two {n i : ℕ} (hn : 9 ≤ n) (hi : i < n) :
    circulantFourColorVal n i ≠
      circulantFourColorVal n (if i + 2 < n then i + 2 else i + 2 - n) := by
  intro heq
  have hval : circulantFourColorNat n i =
      circulantFourColorNat n (if i + 2 < n then i + 2 else i + 2 - n) := congr_arg Fin.val heq
  dsimp only [circulantFourColorNat] at hval
  have hrem4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem4 with hr | hr | hr | hr <;> simp only [hr] at hval <;> split_ifs at hval <;> omega

/-- For every `n ≥ 9`, the circulant graph `circulantOneTwoGraph n` has chromatic number `3` when
`3 ∣ n` and `4` otherwise. -/
theorem chromaticNumber_circulantOneTwoGraph {n : ℕ} (hn : 9 ≤ n) :
    (circulantOneTwoGraph n).chromaticNumber = if 3 ∣ n then 3 else 4 := by
  have hfact : Fact (1 < n) := ⟨by omega⟩
  have hne0 : NeZero n := ⟨by omega⟩
  obtain ⟨hv1, _, hv2, _⟩ := zmod_vals_one_two hn
  have hval_add1 : ∀ a : ZMod n,
      (a + 1).val = if a.val + 1 = n then 0 else a.val + 1 := by
    intro a
    have ha := a.val_lt
    rw [ZMod.val_add, hv1]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hval_add2 : ∀ a : ZMod n,
      (a + 2).val = if a.val + 2 < n then a.val + 2 else a.val + 2 - n := by
    intro a
    have ha := a.val_lt
    rw [ZMod.val_add, hv2]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc
        (a.val + 2) % n = ((a.val + 2 - n) + n) % n := by congr 1; omega
        _ = a.val + 2 - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hadj_cases : ∀ {x y : ZMod n}, (circulantOneTwoGraph n).Adj x y →
      y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 := by
    intro x y hadj
    rw [circulantOneTwoGraph, addCayley_adj] at hadj
    have hmem : -x + y ∈ circulantOneTwoSet n := by
      rcases hadj.2 with h1 | h2
      · exact h1
      · have hm : -(-x + y) ∈ circulantOneTwoSet n := by convert h2 using 1; abel
        have hmn : -x + y ∈ -circulantOneTwoSet n := by simpa only [mem_neg] using hm
        rwa [← circulantOneTwoSet_symm n] at hmn
    simp only [circulantOneTwoSet, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination -h)))
  split_ifs with hdvd3
  · apply le_antisymm
    · rcases hdvd3 with ⟨q, hnq⟩
      change (circulantOneTwoGraph n).chromaticNumber ≤ (3 : ℕ)
      refine chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk (fun x ↦ ⟨x.val % 3, by omega⟩) fun {x y} hadj heq ↦ ?_⟩
      have hval := congr_arg Fin.val heq
      dsimp only at hval
      rcases hadj_cases hadj with rfl | rfl | rfl | rfl
      · rw [hval_add1 x] at hval; have := x.val_lt; split_ifs at hval <;> omega
      · rw [hval_add1 y] at hval; have := y.val_lt; split_ifs at hval <;> omega
      · rw [hval_add2 x] at hval; have := x.val_lt; split_ifs at hval <;> omega
      · rw [hval_add2 y] at hval; have := y.val_lt; split_ifs at hval <;> omega
    · by_contra hlt
      have hle2 : (circulantOneTwoGraph n).chromaticNumber ≤ (2 : ℕ) :=
        Order.le_of_lt_add_one (not_le.mp hlt)
      exact not_isBipartite_circulantOneTwoGraph hn (chromaticNumber_le_iff_colorable.mp hle2)
  · apply le_antisymm
    · change (circulantOneTwoGraph n).chromaticNumber ≤ (4 : ℕ)
      refine chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk (fun x ↦ circulantFourColorVal n x.val) fun {x y} hadj heq ↦ ?_⟩
      rcases hadj_cases hadj with rfl | rfl | rfl | rfl
      · rw [hval_add1 x] at heq
        exact circulantFourColorVal_step_one hn heq
      · rw [hval_add1 y] at heq
        exact circulantFourColorVal_step_one hn heq.symm
      · rw [hval_add2 x] at heq
        exact circulantFourColorVal_step_two hn x.val_lt heq
      · rw [hval_add2 y] at heq
        exact circulantFourColorVal_step_two hn y.val_lt heq.symm
    · by_contra hlt
      have hle3 : (circulantOneTwoGraph n).chromaticNumber ≤ (3 : ℕ) :=
        Order.le_of_lt_add_one (not_le.mp hlt)
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle3
      have hper3 : ∀ x : ZMod n, c (x + 3) = c x := by
        intro x
        have h01 := circulantOneTwo_adj_add_one hn x
        have h12 : (circulantOneTwoGraph n).Adj (x + 1) (x + 2) := by
          convert circulantOneTwo_adj_add_one hn (x + 1) using 1; ring
        have h02 := circulantOneTwo_adj_add_two hn x
        have h23 : (circulantOneTwoGraph n).Adj (x + 2) (x + 3) := by
          convert circulantOneTwo_adj_add_one hn (x + 2) using 1; ring
        have h13 : (circulantOneTwoGraph n).Adj (x + 1) (x + 3) := by
          convert circulantOneTwo_adj_add_two hn (x + 1) using 1; ring
        have hne01 : (c x).1 ≠ (c (x + 1)).1 := fun h ↦ c.valid h01 (Fin.ext h)
        have hne12 : (c (x + 1)).1 ≠ (c (x + 2)).1 := fun h ↦ c.valid h12 (Fin.ext h)
        have hne02 : (c x).1 ≠ (c (x + 2)).1 := fun h ↦ c.valid h02 (Fin.ext h)
        have hne23 : (c (x + 2)).1 ≠ (c (x + 3)).1 := fun h ↦ c.valid h23 (Fin.ext h)
        have hne13 : (c (x + 1)).1 ≠ (c (x + 3)).1 := fun h ↦ c.valid h13 (Fin.ext h)
        have := (c x).2; have := (c (x + 1)).2; have := (c (x + 2)).2; have := (c (x + 3)).2
        exact Fin.ext (by omega)
      have h3k : ∀ k : ℕ, c ((3 * k : ℕ) : ZMod n) = c 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hcast : ((3 * (k + 1) : ℕ) : ZMod n) = ((3 * k : ℕ) : ZMod n) + 3 := by
            push_cast; ring
          rw [hcast, hper3, ih]
      have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hrem with hr1 | hr2
      · let k := (2 * n + 1) / 3
        have hk : 3 * k = 2 * n + 1 := by omega
        have hk_cast : ((3 * k : ℕ) : ZMod n) = 1 := by
          rw [hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]
        have hc10 : c 1 = c 0 := hk_cast ▸ h3k k
        have hadj01 := circulantOneTwo_adj_add_one hn 0
        simp only [zero_add] at hadj01
        exact c.valid hadj01 hc10.symm
      · let k := (n + 1) / 3
        have hk : 3 * k = n + 1 := by omega
        have hk_cast : ((3 * k : ℕ) : ZMod n) = 1 := by
          rw [hk, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        have hc10 : c 1 = c 0 := hk_cast ▸ h3k k
        have hadj01 := circulantOneTwo_adj_add_one hn 0
        simp only [zero_add] at hadj01
        exact c.valid hadj01 hc10.symm

private def circulantLiftVal {n : ℕ} (s : circulantOneTwoSet n) : ℤ :=
  if s.1 = 1 then 1
  else if s.1 = -1 then -1
  else if s.1 = 2 then 2
  else -2

private theorem circulantOneTwo_distinct {n : ℕ} (hn : 9 ≤ n) :
    (1 : ZMod n) ≠ -1 ∧ (1 : ZMod n) ≠ 2 ∧ (1 : ZMod n) ≠ -2 ∧
      (-1 : ZMod n) ≠ 2 ∧ (-1 : ZMod n) ≠ -2 ∧ (2 : ZMod n) ≠ -2 := by
  obtain ⟨hv1, hvm1, hv2, hvm2⟩ := zmod_vals_one_two hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congr_arg ZMod.val h <;> omega

private theorem cast_circulantLiftVal {n : ℕ} (hn : 9 ≤ n) (s : circulantOneTwoSet n) :
    (circulantLiftVal s : ZMod n) = s.1 := by
  obtain ⟨h1m1, h12, h1m2, hm12, hm1m2, h2m2⟩ := circulantOneTwo_distinct hn
  rcases s with ⟨x, hx⟩
  simp only [circulantOneTwoSet, mem_insert_iff, mem_singleton_iff] at hx
  dsimp only [circulantLiftVal]
  rcases hx with rfl | rfl | rfl | rfl
  · simp
  · simp [Ne.symm h1m1]
  · simp [Ne.symm h12, Ne.symm hm12]
  · simp [Ne.symm h1m2, Ne.symm hm1m2, Ne.symm h2m2]

/-- For every `n ≥ 9` and every base vertex `v₀ : ZMod n`, the discrete fundamental group of
`circulantOneTwoGraph n = Cay(ℤ/nℤ, {±1, ±2})` is isomorphic to `Multiplicative (ℤ × ℤ)`. -/
def discreteFundamentalGroupCirculantOneTwoMulEquiv {n : ℕ} (hn : 9 ≤ n) (v₀ : ZMod n) :
    DiscreteFundamentalGroup (circulantOneTwoGraph n) v₀ ≃* Multiplicative (ℤ × ℤ) := by
  let S := circulantOneTwoSet n
  have hsymm : S = -S := circulantOneTwoSet_symm n
  have h0 : (0 : ZMod n) ∉ S := zero_not_mem_circulantOneTwoSet hn
  obtain ⟨h1m1, h12, h1m2, hm12, hm1m2, h2m2⟩ := circulantOneTwo_distinct hn
  let s1 : S := ⟨1, by simp [S, circulantOneTwoSet]⟩
  let sm1 : S := ⟨-1, by simp [S, circulantOneTwoSet]⟩
  let s2 : S := ⟨2, by simp [S, circulantOneTwoSet]⟩
  let sm2 : S := ⟨-2, by simp [S, circulantOneTwoSet]⟩
  have hs_cases : ∀ t : S, t = s1 ∨ t = sm1 ∨ t = s2 ∨ t = sm2 := by
    rintro ⟨x, hx⟩
    simp only [S, circulantOneTwoSet, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hs_ne : s1 ≠ sm1 ∧ s1 ≠ s2 ∧ s1 ≠ sm2 ∧ sm1 ≠ s2 ∧ sm1 ≠ sm2 ∧ s2 ≠ sm2 :=
    ⟨fun h ↦ h1m1 (congr_arg Subtype.val h),
     fun h ↦ h12 (congr_arg Subtype.val h),
     fun h ↦ h1m2 (congr_arg Subtype.val h),
     fun h ↦ hm12 (congr_arg Subtype.val h),
     fun h ↦ hm1m2 (congr_arg Subtype.val h),
     fun h ↦ h2m2 (congr_arg Subtype.val h)⟩
  let uHom : (S →₀ ℤ) →+ ℤ :=
    { toFun := fun f ↦ f s1 - f sm1
      map_zero' := by simp
      map_add' := fun f g ↦ by simp; ring }
  let vHom : (S →₀ ℤ) →+ ℤ :=
    { toFun := fun f ↦ f s2 - f sm2
      map_zero' := by simp
      map_add' := fun f g ↦ by simp; ring }
  have hu_apply : ∀ f : S →₀ ℤ, uHom f = f s1 - f sm1 := fun _ ↦ rfl
  have hv_apply : ∀ f : S →₀ ℤ, vHom f = f s2 - f sm2 := fun _ ↦ rfl
  have hunit : ∀ t : S,
      uHom (Finsupp.single t 1) + 2 * vHom (Finsupp.single t 1) = circulantLiftVal t ∧
        ((uHom (Finsupp.single t 1) = 1 ∧ vHom (Finsupp.single t 1) = 0) ∨
         (uHom (Finsupp.single t 1) = -1 ∧ vHom (Finsupp.single t 1) = 0) ∨
         (uHom (Finsupp.single t 1) = 0 ∧ vHom (Finsupp.single t 1) = 1) ∨
         (uHom (Finsupp.single t 1) = 0 ∧ vHom (Finsupp.single t 1) = -1)) := by
    intro t
    rcases hs_cases t with rfl | rfl | rfl | rfl
    · simp [hu_apply, hv_apply, circulantLiftVal, s1, hs_ne.1, hs_ne.2.1, hs_ne.2.2.1]
    · simp [hu_apply, hv_apply, circulantLiftVal, sm1, Ne.symm h1m1, Ne.symm hs_ne.1,
        hs_ne.2.2.2.1, hs_ne.2.2.2.2.1]
    · simp [hu_apply, hv_apply, circulantLiftVal, s2, Ne.symm h12, Ne.symm hm12,
        Ne.symm hs_ne.2.1, Ne.symm hs_ne.2.2.2.1, hs_ne.2.2.2.2.2]
    · simp [hu_apply, hv_apply, circulantLiftVal, sm2, Ne.symm h1m2, Ne.symm hm1m2,
        Ne.symm h2m2, Ne.symm hs_ne.2.2.1, Ne.symm hs_ne.2.2.2.2.1, Ne.symm hs_ne.2.2.2.2.2]
  have hbounds : ∀ t : S,
      let u := uHom (Finsupp.single t 1)
      let v := vHom (Finsupp.single t 1)
      u + 2 * v = circulantLiftVal t ∧ -2 ≤ u + 2 * v ∧ u + 2 * v ≤ 2 ∧
        (u + v) % 2 = 1 ∧ -1 ≤ u - v ∧ u - v ≤ 1 := by
    intro t
    obtain ⟨huv, hcases⟩ := hunit t
    refine ⟨huv, ?_⟩
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
  have heval_eq : ∀ f : S →₀ ℤ, evalSteps S f = ((uHom f + 2 * vHom f : ℤ) : ZMod n) := by
    intro f
    refine Finsupp.induction f (by simp) fun t c g _ _ ih ↦ ?_
    rw [map_add, evalSteps_single, ih, map_add, map_add]
    have htc : Finsupp.single t c = c • Finsupp.single t (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hlin : (uHom (Finsupp.single t c) + uHom g) +
        2 * (vHom (Finsupp.single t c) + vHom g) =
        c * circulantLiftVal t + (uHom g + 2 * vHom g) := by
      rw [htc, map_zsmul, map_zsmul]
      simp only [zsmul_eq_mul]
      linear_combination c * (hunit t).1
    rw [hlin]
    push_cast
    rw [cast_circulantLiftVal hn t, zsmul_eq_mul]
  have hdvd_rel : ∀ r : relationLattice S, (n : ℤ) ∣ (uHom r.1 + 2 * vHom r.1) := by
    intro r
    have h0_eval : evalSteps S r.1 = 0 := mem_relationLattice_iff.mp r.2
    rw [heval_eq] at h0_eval
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h0_eval
  let phiRel : relationLattice S →+ ℤ × ℤ :=
    { toFun := fun r ↦ ((uHom r.1 + 2 * vHom r.1) / (n : ℤ), vHom r.1)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        ext
        · change (uHom (a.1 + b.1) + 2 * vHom (a.1 + b.1)) / (n : ℤ) =
            (uHom a.1 + 2 * vHom a.1) / (n : ℤ) + (uHom b.1 + 2 * vHom b.1) / (n : ℤ)
          have hsum : uHom (a.1 + b.1) + 2 * vHom (a.1 + b.1) =
              (uHom a.1 + 2 * vHom a.1) + (uHom b.1 + 2 * vHom b.1) := by
            rw [map_add, map_add]; ring
          rw [hsum, Int.add_ediv_of_dvd_left (hdvd_rel a)]
        · exact map_add vHom a.1 b.1 }
  have hamb_zero : ∀ {x : S →₀ ℤ},
      x ∈ homotopyRelationAmbSubgroup S hsymm → uHom x = 0 ∧ vHom x = 0 := by
    intro x hx
    refine homotopyRelationAmbSubgroup_induction hsymm
      (p := fun z ↦ uHom z = 0 ∧ vHom z = 0) ?_ ?_ ?_ ?_ ?_ hx
    · intro t
      rcases hs_cases t with rfl | rfl | rfl | rfl
      · have hneg_t : symmNeg hsymm s1 = sm1 := Subtype.ext (by simp [s1, sm1])
        rw [hneg_t, map_add, map_add, hu_apply, hu_apply, hv_apply, hv_apply]
        simp [hs_ne.1, Ne.symm hs_ne.1, hs_ne.2.1, hs_ne.2.2.1, hs_ne.2.2.2.1, hs_ne.2.2.2.2.1]
      · have hneg_t : symmNeg hsymm sm1 = s1 := Subtype.ext (by simp [s1, sm1])
        rw [hneg_t, map_add, map_add, hu_apply, hu_apply, hv_apply, hv_apply]
        simp [hs_ne.1, Ne.symm hs_ne.1, hs_ne.2.1, hs_ne.2.2.1, hs_ne.2.2.2.1, hs_ne.2.2.2.2.1]
      · have hneg_t : symmNeg hsymm s2 = sm2 := Subtype.ext (by simp [s2, sm2])
        rw [hneg_t, map_add, map_add, hu_apply, hu_apply, hv_apply, hv_apply]
        simp [Ne.symm hs_ne.2.1, Ne.symm hs_ne.2.2.1, Ne.symm hs_ne.2.2.2.1,
          Ne.symm hs_ne.2.2.2.2.1, hs_ne.2.2.2.2.2, Ne.symm hs_ne.2.2.2.2.2]
      · have hneg_t : symmNeg hsymm sm2 = s2 := Subtype.ext (by simp [s2, sm2])
        rw [hneg_t, map_add, map_add, hu_apply, hu_apply, hv_apply, hv_apply]
        simp [Ne.symm hs_ne.2.1, Ne.symm hs_ne.2.2.1, Ne.symm hs_ne.2.2.2.1,
          Ne.symm hs_ne.2.2.2.2.1, hs_ne.2.2.2.2.2, Ne.symm hs_ne.2.2.2.2.2]
    · intro a b c d hsum
      have hba := hbounds a; have hbb := hbounds b
      have hbc := hbounds c; have hbd := hbounds d
      let U := uHom (Finsupp.single a 1 + Finsupp.single b 1 -
        Finsupp.single c 1 - Finsupp.single d 1)
      let V := vHom (Finsupp.single a 1 + Finsupp.single b 1 -
        Finsupp.single c 1 - Finsupp.single d 1)
      change U = 0 ∧ V = 0
      have hU_exp : U = uHom (Finsupp.single a 1) + uHom (Finsupp.single b 1) -
          uHom (Finsupp.single c 1) - uHom (Finsupp.single d 1) := by
        simp [U, map_sub, map_add]
      have hV_exp : V = vHom (Finsupp.single a 1) + vHom (Finsupp.single b 1) -
          vHom (Finsupp.single c 1) - vHom (Finsupp.single d 1) := by
        simp [V, map_sub, map_add]
      have hcast_sum : ((U + 2 * V : ℤ) : ZMod n) = 0 := by
        have hlin : U + 2 * V = circulantLiftVal a + circulantLiftVal b -
            circulantLiftVal c - circulantLiftVal d := by
          rw [hU_exp, hV_exp]
          omega
        rw [hlin]
        push_cast
        rw [cast_circulantLiftVal hn a, cast_circulantLiftVal hn b,
          cast_circulantLiftVal hn c, cast_circulantLiftVal hn d]
        linear_combination hsum
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hcast_sum
      have hUV_bound : -8 ≤ U + 2 * V ∧ U + 2 * V ≤ 8 := by
        rw [hU_exp, hV_exp]; omega
      have hn_int : (9 : ℤ) ≤ (n : ℤ) := by omega
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hneg | hpos
        · have hk_le : k ≤ -1 := by omega
          have hmul : (n : ℤ) * k ≤ -9 := by nlinarith
          omega
        · have hk_ge : 1 ≤ k := by omega
          have hmul : 9 ≤ (n : ℤ) * k := by nlinarith
          omega
      have hU2V_zero : U + 2 * V = 0 := by rw [hk, hk0, mul_zero]
      rw [hU_exp, hV_exp] at hU2V_zero ⊢
      omega
    · exact ⟨map_zero uHom, map_zero vHom⟩
    · intro _ _ ih1 ih2
      exact ⟨by rw [map_add, ih1.1, ih2.1, add_zero], by rw [map_add, ih1.2, ih2.2, add_zero]⟩
    · intro _ ih
      exact ⟨by rw [map_neg, ih.1, neg_zero], by rw [map_neg, ih.2, neg_zero]⟩
  let phiQuot : relationLattice S ⧸ homotopyRelationSubgroup S hsymm →+ ℤ × ℤ :=
    QuotientAddGroup.lift (homotopyRelationSubgroup S hsymm) phiRel fun r hr ↦ by
      obtain ⟨hu0, hv0⟩ := hamb_zero ((mem_homotopyRelationSubgroup_iff hsymm).mp hr)
      ext <;> simp [phiRel, hu0, hv0]
  have hphi_bij : Function.Bijective phiQuot := by
    refine ⟨?_, ?_⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [AddMonoidHom.mem_ker] at hq
      have hv0 : vHom r.1 = 0 := congr_arg Prod.snd hq
      have hdiv0 : (uHom r.1 + 2 * vHom r.1) / (n : ℤ) = 0 := congr_arg Prod.fst hq
      have hu2v0 : uHom r.1 + 2 * vHom r.1 = 0 := by
        have hmul := Int.mul_ediv_cancel' (hdvd_rel r)
        rw [hdiv0, mul_zero] at hmul
        exact hmul.symm
      have hu0 : uHom r.1 = 0 := by omega
      have hfs1 : r.1 s1 = r.1 sm1 := by rw [hu_apply] at hu0; omega
      have hfs2 : r.1 s2 = r.1 sm2 := by rw [hv_apply] at hv0; omega
      have hr_eq : r.1 =
          r.1 s1 • (Finsupp.single s1 1 + Finsupp.single sm1 1) +
            r.1 s2 • (Finsupp.single s2 1 + Finsupp.single sm2 1) := by
        ext t
        simp only [smul_add, Finsupp.add_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
        rcases hs_cases t with rfl | rfl | rfl | rfl
        · simp [Ne.symm hs_ne.1, Ne.symm hs_ne.2.1, Ne.symm hs_ne.2.2.1]
        · simp [hs_ne.1, Ne.symm hs_ne.2.2.2.1, Ne.symm hs_ne.2.2.2.2.1, hfs1]
        · simp [hs_ne.2.1, hs_ne.2.2.2.1, Ne.symm hs_ne.2.2.2.2.2]
        · simp [hs_ne.2.2.1, hs_ne.2.2.2.2.1, hs_ne.2.2.2.2.2, hfs2]
      have hspur1 : Finsupp.single s1 1 + Finsupp.single sm1 1 ∈
          homotopyRelationAmbSubgroup S hsymm := by
        have hneg : symmNeg hsymm s1 = sm1 := Subtype.ext (by simp [s1, sm1])
        rw [← hneg]
        exact spur_mem_homotopyRelationAmbSubgroup hsymm s1
      have hspur2 : Finsupp.single s2 1 + Finsupp.single sm2 1 ∈
          homotopyRelationAmbSubgroup S hsymm := by
        have hneg : symmNeg hsymm s2 = sm2 := Subtype.ext (by simp [s2, sm2])
        rw [← hneg]
        exact spur_mem_homotopyRelationAmbSubgroup hsymm s2
      have hmem_amb : r.1 ∈ homotopyRelationAmbSubgroup S hsymm := by
        rw [hr_eq]
        exact (homotopyRelationAmbSubgroup S hsymm).add_mem
          ((homotopyRelationAmbSubgroup S hsymm).zsmul_mem hspur1 _)
          ((homotopyRelationAmbSubgroup S hsymm).zsmul_mem hspur2 _)
      exact (QuotientAddGroup.eq_zero_iff r).mpr
        ((mem_homotopyRelationSubgroup_iff hsymm).mpr hmem_amb)
    · rintro ⟨a, b⟩
      let f : S →₀ ℤ := Finsupp.single s1 (a * (n : ℤ) - 2 * b) + Finsupp.single s2 b
      have huf : uHom f = a * (n : ℤ) - 2 * b := by
        rw [map_add, hu_apply, hu_apply]
        simp [hs_ne.1, Ne.symm hs_ne.2.1, hs_ne.2.2.2.1]
      have hvf : vHom f = b := by
        rw [map_add, hv_apply, hv_apply]
        simp [hs_ne.2.1, hs_ne.2.2.1, Ne.symm hs_ne.2.2.2.2.2]
      have hf_rel : f ∈ relationLattice S := by
        rw [mem_relationLattice_iff, heval_eq, huf, hvf]
        have hsum : a * (n : ℤ) - 2 * b + 2 * b = a * (n : ℤ) := by ring
        rw [hsum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
      refine ⟨QuotientAddGroup.mk ⟨f, hf_rel⟩, ?_⟩
      change ((uHom f + 2 * vHom f) / (n : ℤ), vHom f) = (a, b)
      rw [huf, hvf]
      have hsum : a * (n : ℤ) - 2 * b + 2 * b = a * (n : ℤ) := by ring
      rw [hsum, Int.mul_ediv_cancel _ (by omega)]
  exact (discreteFundamentalGroupAddCayleyAnyBaseMulEquiv hsymm h0 v₀).trans
    (AddEquiv.toMultiplicative (AddEquiv.ofBijective phiQuot hphi_bij))

/-- Explicit pair (`circulantOneTwoGraph 9` and `circulantOneTwoGraph 10`) demonstrating both that
a connected non-bipartite graph with torsion-free nontrivial discrete fundamental group can have
chromatic number `3` and that `DiscreteFundamentalGroup X v₀` does not determine
`X.chromaticNumber`. -/
theorem exists_connected_nonBipartite_same_pi1_diff_chromaticNumber :
    (circulantOneTwoGraph 9).Connected ∧ ¬ (circulantOneTwoGraph 9).IsBipartite ∧
      (circulantOneTwoGraph 10).Connected ∧ ¬ (circulantOneTwoGraph 10).IsBipartite ∧
      Nonempty (DiscreteFundamentalGroup (circulantOneTwoGraph 9) 0 ≃* Multiplicative (ℤ × ℤ)) ∧
      Nonempty (DiscreteFundamentalGroup (circulantOneTwoGraph 10) 0 ≃* Multiplicative (ℤ × ℤ)) ∧
      (circulantOneTwoGraph 9).chromaticNumber = 3 ∧
      (circulantOneTwoGraph 10).chromaticNumber = 4 := by
  refine ⟨connected_circulantOneTwoGraph (by decide),
    not_isBipartite_circulantOneTwoGraph (by decide),
    connected_circulantOneTwoGraph (by decide),
    not_isBipartite_circulantOneTwoGraph (by decide),
    ⟨discreteFundamentalGroupCirculantOneTwoMulEquiv (by decide) 0⟩,
    ⟨discreteFundamentalGroupCirculantOneTwoMulEquiv (by decide) 0⟩, ?_, ?_⟩
  · rw [chromaticNumber_circulantOneTwoGraph (by decide)]
    simp
  · rw [chromaticNumber_circulantOneTwoGraph (by decide)]
    simp

/-! ### Surface Quadrangulation Consequences -/

/-- Combinatorial form of Youngs' theorem: if `Q` is a connected graph whose discrete fundamental
group `DiscreteFundamentalGroup Q v₀` is isomorphic to `Multiplicative (ZMod 2)`, then
`Q.chromaticNumber ≠ 3`. -/
theorem chromaticNumber_ne_three_of_discreteFundamentalGroup_zmod_two
    {V : Type u} {Q : SimpleGraph V} (hconn : Q.Connected) {v₀ : V}
    (hpi1 : Nonempty (DiscreteFundamentalGroup Q v₀ ≃* Multiplicative (ZMod 2))) :
    Q.chromaticNumber ≠ 3 := by
  obtain ⟨e⟩ := hpi1
  by_cases hbip : Q.IsBipartite
  · have hle2 : Q.chromaticNumber ≤ 2 := chromaticNumber_le_two_iff_isBipartite.mpr hbip
    intro h3
    rw [h3] at hle2
    norm_num at hle2
  · have htors : IsMulTorsion (DiscreteFundamentalGroup Q v₀) := by
      intro g
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨2, by decide, e.injective ?_⟩
      rw [map_pow, map_one]
      have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
      exact h2 (e g)
    have hge4 := chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup hconn hbip htors
    intro h3
    rw [h3] at hge4
    norm_num at hge4

/-- Non-abelian discrete `π₁` obstruction to abelian Cayley graph structure: if a graph `Q` has two
elements in `DiscreteFundamentalGroup Q v₀` that do not commute, then `Q` is not isomorphic to
`addCayley S` for any additive abelian group `G` and symmetric subset `S ⊆ G`. -/
theorem not_nonempty_iso_addCayley_of_not_mul_comm_discreteFundamentalGroup
    {V : Type u} {Q : SimpleGraph V} {v₀ : V}
    (hnc : ∃ a b : DiscreteFundamentalGroup Q v₀, a * b ≠ b * a)
    {G : Type v} [AddCommGroup G] {S : Set G} (hsymm : S = -S) :
    ¬ Nonempty (Q ≃g addCayley S) := by
  rintro ⟨iso⟩
  obtain ⟨a, b, hab⟩ := hnc
  let e := discreteFundamentalGroupIsoMulEquiv iso v₀
  apply hab
  apply e.injective
  rw [map_mul, map_mul]
  exact mul_comm_discreteFundamentalGroup_addCayley hsymm (iso v₀) (e a) (e b)

end Papers.arxiv_2410_11028
