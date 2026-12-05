module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Regular
public import Papers.arxiv_2403_13715.MultiEgs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Depth-$2$ Congruence Quotients and Zero-Sum Exponent Upper Bounds for Multi-EGS-Groups

This module formalizes the depth-$2$ congruence quotient order formula, the regular $p$-group
exponent-$p$ criterion at depth $2$, and the submultiplicative exponent upper bound under the
zero-sum condition from Section 3 (lines 450–521) of Elena Maini, *Multi-EGS-groups: exponent of
congruence quotients* (`arXiv:2403.13715`, `main.tex`), in Lean with
standard axioms on `TreeAut (Fin p)`:

1. **Cyclic zero-extension $\overline{W} \subseteq (\mathbb{F}_p)^p$ (`cyclicZeroExtend`,
   `cyclicZeroExtendSet`)**:
   Extending a defining vector $e \in (\mathbb{F}_p)^{p-1}$ by placing $0$ at ray index
   $j \in \mathrm{Fin}\,p$ and cyclically shifted entries $e_{\mathrm{cyclicShiftIdx}(x \ne j)}$ off
   $j$, linearity in $e$, cyclic shift equivariance, coordinate sum preservation
   $\sum_{x \in \mathrm{Fin}\,p} \overline{e}^{(j)}_x = \sum_{i \in \mathrm{Fin}(p - 1)} e_i$, and
   the union set $\overline{W}$ across all $j \in \mathrm{Fin}\,p$.
2. **First-level stabilizer generation and exact order of $K_2$**:
   Generation of $\mathrm{St}_K(1)$ by `rootedCycle p`-conjugates of directed automorphisms
   (`levelStabilizer_multiEgsGroup_one`, `levelStabilizer_ggsGroup_one`), injection of
   $\mathrm{St}_{K_2}(1)$ onto the $\mathbb{F}_p$-subspace spanned by
   $\bigcup_{j} \overline{E^{(j)}}$, and the exact cardinality formula $|K_2| = p^{t + 1}$
   (`natCard_congruenceQuotient_multiEgsGroup_two`).
3. **Depth-$2$ exponent $p$ and inductive upper bound under zero-sum**:
   When every $e \in E_j$ has zero coordinate sum, $\langle \overline{E^{(j)}} : j \rangle$ lies in
   the zero-sum hyperplane of $(\mathbb{F}_p)^p$ of dimension $p - 1$, yielding $|K_2| \le p^p$,
   Philip Hall $p$-regularity of $K_2$, exact exponent $\exp(K_2) = p$, and the inductive
   submultiplicative upper bound $\exp(K_n) \le p^{\lfloor (n + 1) / 2 \rfloor}$ for all $n \ge 1$.

## Main declarations

- `cyclicZeroExtend`, `cyclicZeroExtend_shift`, `sum_cyclicZeroExtend`,
  `cyclicZeroExtendSet`, `mem_cyclicZeroExtendSet_iff`
- `levelStabilizer_multiEgsGroup_one`, `levelStabilizer_ggsGroup_one`,
  `natCard_congruenceQuotient_multiEgsGroup_two`,
  `natCard_congruenceQuotient_two_of_eq_multiEgsGroup`
- `finrank_span_cyclicZeroExtendSet_le_pred_of_sum_eq_zero`,
  `natCard_congruenceQuotient_multiEgsGroup_two_le_pow_self`,
  `isRegularPGroup_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero`,
  `exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero`,
  `exponent_congruenceQuotient_multiEgsGroup_dvd_of_sum_eq_zero`,
  `exponent_congruenceQuotient_multiEgsGroup_le_of_sum_eq_zero`,
  `exponent_congruenceQuotient_ggsGroup_two_of_sum_eq_zero`,
  `exponent_congruenceQuotient_ggsGroup_le_of_sum_eq_zero`

## Source correspondence

Anchored to `main.tex`:

- Section 3, cyclic zero-extension notation $\overline{W}$ (ll. 451–454):
  `cyclicZeroExtend`, `cyclicZeroExtend_shift`, `sum_cyclicZeroExtend`,
  `cyclicZeroExtendSet`, `mem_cyclicZeroExtendSet_iff`.
- Section 3, Lemma `\label{L11}` and generation of $\mathrm{St}_K(1)$ by $\Delta$ (ll. 455–493, and
  cited in Lemma `\label{L5}` at l. 541):
  `levelStabilizer_multiEgsGroup_one`, `levelStabilizer_ggsGroup_one`,
  `natCard_congruenceQuotient_multiEgsGroup_two`,
  `natCard_congruenceQuotient_two_of_eq_multiEgsGroup`.
- Section 3, Lemma `\label{L22}` (ll. 495–502):
  `finrank_span_cyclicZeroExtendSet_le_pred_of_sum_eq_zero`,
  `natCard_congruenceQuotient_multiEgsGroup_two_le_pow_self`,
  `isRegularPGroup_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero`,
  `exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero`,
  `exponent_congruenceQuotient_ggsGroup_two_of_sum_eq_zero`.
- Section 3, Proposition `\label{C10}` (ll. 506–520):
  `exponent_congruenceQuotient_multiEgsGroup_dvd_of_sum_eq_zero`,
  `exponent_congruenceQuotient_multiEgsGroup_le_of_sum_eq_zero`,
  `exponent_congruenceQuotient_ggsGroup_le_of_sum_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing

/-! ### 1. Cyclic Zero-Extension $\overline{W} \subseteq (\mathbb{F}_p)^p$ -/

section CyclicZeroExtend

/-- Cyclic zero-extension of a defining vector $e \in (\mathbb{F}_p)^{p-1}$ at coordinate
$j \in \mathrm{Fin}\,p$, taking value $0$ at $x = j$ and $e_{\mathrm{cyclicShiftIdx}(x \ne j)}$ at
$x \ne j$. -/
def cyclicZeroExtend {p : ℕ} (j : Fin p) (e : Fin (p - 1) → ZMod p) : Fin p → ZMod p :=
  fun x ↦ if hx : x = j then 0 else e (cyclicShiftIdx hx)

/-- Definitional unfolding of `cyclicZeroExtend j e`. -/
theorem cyclicZeroExtend_def {p : ℕ} (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j e = fun x ↦ if hx : x = j then 0 else e (cyclicShiftIdx hx) := rfl

/-- Pointwise evaluation of `cyclicZeroExtend j e` at `x : Fin p`. -/
theorem cyclicZeroExtend_apply {p : ℕ} (j : Fin p) (e : Fin (p - 1) → ZMod p) (x : Fin p) :
    cyclicZeroExtend j e x = if hx : x = j then 0 else e (cyclicShiftIdx hx) := rfl

@[simp, grind =]
theorem cyclicZeroExtend_self {p : ℕ} (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j e j = 0 := by
  simp [cyclicZeroExtend]

/-- Off the zero-inserted coordinate $j$, `cyclicZeroExtend j e x` evaluates $e$ at
`cyclicShiftIdx hx`. -/
theorem cyclicZeroExtend_of_ne {p : ℕ} {x j : Fin p} (hx : x ≠ j) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j e x = e (cyclicShiftIdx hx) := by
  simp [cyclicZeroExtend, hx]

@[simp, grind =]
theorem cyclicZeroExtend_zero {p : ℕ} (j : Fin p) :
    cyclicZeroExtend j (0 : Fin (p - 1) → ZMod p) = 0 := by
  ext x
  by_cases hx : x = j <;> simp [cyclicZeroExtend_apply, hx]

@[simp, grind =]
theorem cyclicZeroExtend_add {p : ℕ} (j : Fin p) (e₁ e₂ : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j (e₁ + e₂) = cyclicZeroExtend j e₁ + cyclicZeroExtend j e₂ := by
  ext x
  by_cases hx : x = j <;> simp [cyclicZeroExtend_apply, hx]

@[simp, grind =]
theorem cyclicZeroExtend_neg {p : ℕ} (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j (-e) = -cyclicZeroExtend j e := by
  ext x
  by_cases hx : x = j <;> simp [cyclicZeroExtend_apply, hx]

theorem cyclicZeroExtend_sub {p : ℕ} (j : Fin p) (e₁ e₂ : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j (e₁ - e₂) = cyclicZeroExtend j e₁ - cyclicZeroExtend j e₂ := by
  rw [sub_eq_add_neg, cyclicZeroExtend_add, cyclicZeroExtend_neg, sub_eq_add_neg]

theorem cyclicZeroExtend_nsmul {p : ℕ} (j : Fin p) (m : ℕ) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j (m • e) = m • cyclicZeroExtend j e := by
  ext x
  by_cases hx : x = j <;> simp [cyclicZeroExtend_apply, hx]

@[simp, grind =]
theorem cyclicZeroExtend_smul {p : ℕ} (j : Fin p) (c : ZMod p) (e : Fin (p - 1) → ZMod p) :
    cyclicZeroExtend j (c • e) = c • cyclicZeroExtend j e := by
  ext x
  by_cases hx : x = j <;> simp [cyclicZeroExtend_apply, hx]

/-- Shifting the zero-inserted coordinate by `k : Fin p` translates `cyclicZeroExtend` by `-k`. -/
theorem cyclicZeroExtend_shift {p : ℕ} (j k : Fin p) (e : Fin (p - 1) → ZMod p) (x : Fin p) :
    cyclicZeroExtend (j + k) e x = cyclicZeroExtend j e (x - k) := by
  let _ : NeZero p := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  by_cases hx : x = j + k
  · subst hx
    rw [cyclicZeroExtend_self, add_sub_cancel_right, cyclicZeroExtend_self]
  · have hx' : x - k ≠ j := fun h ↦ hx (eq_add_of_sub_eq h)
    rw [cyclicZeroExtend_of_ne hx, cyclicZeroExtend_of_ne hx']
    have hidx : cyclicShiftIdx hx' = cyclicShiftIdx hx := by
      rw [← cyclicShiftIdx_add_right k hx']
      congr 1
      exact sub_add_cancel x k
    rw [hidx]

private def offRayEquiv {p : ℕ} [NeZero p] (j : Fin p) :
    {x : Fin p // x ≠ j} ≃ Fin (p - 1) where
  toFun x := cyclicShiftIdx x.2
  invFun i :=
    ⟨j + ((i.val + 1 : ℕ) : Fin p), by
      intro h
      have hzero : ((i.val + 1 : ℕ) : Fin p) = 0 := add_eq_left.mp h
      have hlt : i.val + 1 < p := by
        have := NeZero.pos p
        omega
      have hval := congrArg Fin.val hzero
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hval
      omega⟩
  left_inv x := by
    ext1
    have hsub : x.1 - j ≠ 0 := sub_ne_zero.mpr x.2
    have hpos : 0 < (x.1 - j).val := Nat.pos_of_ne_zero fun hv ↦ hsub (Fin.ext hv)
    have hval : (cyclicShiftIdx x.2).val + 1 = (x.1 - j).val := by
      rw [val_cyclicShiftIdx]
      omega
    change j + (((cyclicShiftIdx x.2).val + 1 : ℕ) : Fin p) = x.1
    rw [hval, Fin.cast_val_eq_self, add_sub_cancel]
  right_inv i := by
    have hlt : i.val + 1 < p := by
      have := NeZero.pos p
      omega
    ext
    change ((j + ((i.val + 1 : ℕ) : Fin p)) - j).val - 1 = i.val
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hlt]
    omega

/-- Summing all coordinates of `cyclicZeroExtend j e` over `Fin p` recovers the coordinate sum of
`e` over `Fin (p - 1)`. -/
theorem sum_cyclicZeroExtend {p : ℕ} [NeZero p] (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    ∑ x : Fin p, cyclicZeroExtend j e x = ∑ i : Fin (p - 1), e i := by
  rw [← Finset.add_sum_erase Finset.univ (cyclicZeroExtend j e) (Finset.mem_univ j),
    cyclicZeroExtend_self, zero_add]
  have herase :
      ∑ x ∈ Finset.univ.erase j, cyclicZeroExtend j e x =
        ∑ x : {x : Fin p // x ≠ j}, e (offRayEquiv j x) := by
    rw [Finset.sum_subtype (Finset.univ.erase j) (fun x ↦ Finset.mem_erase.trans
      (and_iff_left (Finset.mem_univ x)))]
    exact Finset.sum_congr rfl fun x _ ↦ cyclicZeroExtend_of_ne x.2 e
  rw [herase, Equiv.sum_comp (offRayEquiv j) e]

/-- Subset $\overline{W} \subseteq (\mathbb{F}_p)^p$ of all cyclic zero-extensions of vectors in
$W \subseteq (\mathbb{F}_p)^{p-1}$ across all zero-insertion positions $j \in \mathrm{Fin}\,p$. -/
def cyclicZeroExtendSet {p : ℕ} (W : Set (Fin (p - 1) → ZMod p)) : Set (Fin p → ZMod p) :=
  { v | ∃ (j : Fin p) (e : Fin (p - 1) → ZMod p), e ∈ W ∧ v = cyclicZeroExtend j e }

/-- Definitional unfolding of `cyclicZeroExtendSet W`. -/
theorem cyclicZeroExtendSet_def {p : ℕ} (W : Set (Fin (p - 1) → ZMod p)) :
    cyclicZeroExtendSet W =
      { v | ∃ (j : Fin p) (e : Fin (p - 1) → ZMod p), e ∈ W ∧ v = cyclicZeroExtend j e } := rfl

@[simp, grind =]
theorem mem_cyclicZeroExtendSet_iff {p : ℕ} {W : Set (Fin (p - 1) → ZMod p)}
    {v : Fin p → ZMod p} :
    v ∈ cyclicZeroExtendSet W ↔
      ∃ (j : Fin p) (e : Fin (p - 1) → ZMod p), e ∈ W ∧ v = cyclicZeroExtend j e :=
  Iff.rfl

/-- Whenever $e \in W$, `cyclicZeroExtend j e` belongs to `cyclicZeroExtendSet W`. -/
theorem cyclicZeroExtend_mem_cyclicZeroExtendSet {p : ℕ} {W : Set (Fin (p - 1) → ZMod p)}
    (j : Fin p) {e : Fin (p - 1) → ZMod p} (he : e ∈ W) :
    cyclicZeroExtend j e ∈ cyclicZeroExtendSet W :=
  ⟨j, e, he, rfl⟩

end CyclicZeroExtend

/-! ### 2. First-Level Stabilizer Generation and Exact Order of $K_2$ -/

section LevelStabilizerOne

variable {p : ℕ} [NeZero p]

private theorem conj_rootedCycle_zpow_mem_closure_delta
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (k : ℤ) {n : TreeAut (Fin p)}
    (hn : n ∈ Subgroup.closure
      { g : TreeAut (Fin p) |
        ∃ (l j : Fin p) (e : Fin (p - 1) → ZMod p),
          e ∈ E j ∧
            g = rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹ }) :
    rootedCycle p ^ k * n * (rootedCycle p ^ k)⁻¹ ∈
      Subgroup.closure
        { g : TreeAut (Fin p) |
          ∃ (l j : Fin p) (e : Fin (p - 1) → ZMod p),
            e ∈ E j ∧
              g = rootedCycle p ^ l.val * directedAutomorphism j e *
                (rootedCycle p ^ l.val)⁻¹ } := by
  let Δ : Set (TreeAut (Fin p)) :=
    { g | ∃ (l j : Fin p) (e : Fin (p - 1) → ZMod p),
      e ∈ E j ∧ g = rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹ }
  change MulAut.conj (rootedCycle p ^ k) n ∈ Subgroup.closure Δ
  induction hn using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨l, j, e, he, rfl⟩ := hg
    let m : ZMod p := (k : ZMod p) + (l.val : ZMod p)
    let l' : Fin p := ⟨m.val, m.val_lt⟩
    have hpow : rootedCycle p ^ k * rootedCycle p ^ l.val = rootedCycle p ^ l'.val := by
      rw [← rootedCycleZMod_intCast, ← rootedCycleZMod_natCast, ← rootedCycleZMod_add]
      exact rootedCycleZMod_def m
    refine Subgroup.subset_closure ⟨l', j, e, he, ?_⟩
    change rootedCycle p ^ k *
        (rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹) *
        (rootedCycle p ^ k)⁻¹ =
      rootedCycle p ^ l'.val * directedAutomorphism j e * (rootedCycle p ^ l'.val)⁻¹
    rw [show rootedCycle p ^ k *
          (rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹) *
          (rootedCycle p ^ k)⁻¹ =
        (rootedCycle p ^ k * rootedCycle p ^ l.val) * directedAutomorphism j e *
          (rootedCycle p ^ k * rootedCycle p ^ l.val)⁻¹ by simp [mul_assoc], hpow]
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
  | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- The first-level stabilizer $\mathrm{St}_K(1)$ of `multiEgsGroup E` is generated by the
conjugates $a^l b a^{-l}$ ($l \in \mathrm{Fin}\,p$) of directed automorphisms $b$ with defining
vectors in $E_j$. -/
theorem levelStabilizer_multiEgsGroup_one
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    levelStabilizer (multiEgsGroup E) 1 =
      Subgroup.closure
        { g : TreeAut (Fin p) |
          ∃ (l j : Fin p) (e : Fin (p - 1) → ZMod p),
            e ∈ E j ∧
              g = rootedCycle p ^ l.val * directedAutomorphism j e *
                (rootedCycle p ^ l.val)⁻¹ } := by
  let Δ : Set (TreeAut (Fin p)) :=
    { g | ∃ (l j : Fin p) (e : Fin (p - 1) → ZMod p),
      e ∈ E j ∧ g = rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹ }
  have hle : Subgroup.closure Δ ≤ levelStabilizer (multiEgsGroup E) 1 := by
    rw [Subgroup.closure_le]
    rintro g ⟨l, j, e, he, rfl⟩
    rw [SetLike.mem_coe, mem_levelStabilizer_one_iff]
    exact ⟨Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val)
        (directedAutomorphism_mem_multiEgsGroup he))
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val)),
      firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism l.val j e⟩
  refine le_antisymm ?_ hle
  have hdecomp : ∀ g ∈ multiEgsGroup E, ∃ k : ℤ, ∃ n ∈ Subgroup.closure Δ,
      g = rootedCycle p ^ k * n := by
    intro g hg
    rw [multiEgsGroup_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, 1, Subgroup.one_mem _, by simp⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨e, he, rfl⟩ := mem_directedSubgroup_iff.mp hj
        exact ⟨0, directedAutomorphism j e, Subgroup.subset_closure ⟨0, j, e, he, by simp⟩,
          by simp⟩
    | one => exact ⟨0, 1, Subgroup.one_mem _, by simp⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨k₁, n₁, hn₁, rfl⟩ := ihx
      obtain ⟨k₂, n₂, hn₂, rfl⟩ := ihy
      refine ⟨k₁ + k₂,
        (rootedCycle p ^ (-k₂) * n₁ * (rootedCycle p ^ (-k₂))⁻¹) * n₂,
        Subgroup.mul_mem _ (conj_rootedCycle_zpow_mem_closure_delta E (-k₂) hn₁) hn₂, ?_⟩
      rw [zpow_add, zpow_neg, inv_inv]
      simp [mul_assoc]
    | inv _ _ ih =>
      obtain ⟨k, n, hn, rfl⟩ := ih
      refine ⟨-k, rootedCycle p ^ k * n⁻¹ * (rootedCycle p ^ k)⁻¹,
        conj_rootedCycle_zpow_mem_closure_delta E k (Subgroup.inv_mem _ hn), ?_⟩
      rw [mul_inv_rev, zpow_neg]
      simp [mul_assoc]
  intro g hg
  obtain ⟨hgK, hg1⟩ := mem_levelStabilizer_one_iff.mp hg
  obtain ⟨k, n, hn, rfl⟩ := hdecomp g hgK
  have hn1 : n.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp (hle hn)).2
  rw [firstLevelPerm_mul, hn1, mul_one, firstLevelPerm_zpow, firstLevelPerm_rootedCycle] at hg1
  have hak : rootedCycle p ^ k = 1 := by rw [rootedCycle_zpow, hg1, wreathMk_one]
  rwa [hak, one_mul]

/-- The first-level stabilizer $\mathrm{St}_G(1)$ of `ggsGroup e` is generated by the $p$
conjugates $c_l = a^l c a^{-l}$ ($l \in \mathrm{Fin}\,p$) of
$c = \mathrm{directedAutomorphism}\,(\mathrm{lastRay}\,p)\,e$. -/
theorem levelStabilizer_ggsGroup_one (e : Fin (p - 1) → ZMod p) :
    levelStabilizer (ggsGroup e) 1 =
      Subgroup.closure
        (Set.range fun l : Fin p ↦
          rootedCycle p ^ l.val * directedAutomorphism (lastRay p) e *
            (rootedCycle p ^ l.val)⁻¹) := by
  rw [← multiGgsGroup_span_singleton, multiGgsGroup_def, levelStabilizer_multiEgsGroup_one]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro g ⟨l, j, v, hv, rfl⟩
    by_cases hj : j = lastRay p
    · subst hj
      simp only [↓reduceIte, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [directedAutomorphism_smul]
      have hconj :
          rootedCycle p ^ l.val * directedAutomorphism (lastRay p) e ^ c.val *
            (rootedCycle p ^ l.val)⁻¹ =
          (rootedCycle p ^ l.val * directedAutomorphism (lastRay p) e *
            (rootedCycle p ^ l.val)⁻¹) ^ c.val :=
        map_pow (MulAut.conj (rootedCycle p ^ l.val)) (directedAutomorphism (lastRay p) e) c.val
      rw [SetLike.mem_coe, hconj]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self l)) c.val
    · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hv
      subst hv
      rw [SetLike.mem_coe, directedAutomorphism_zero, mul_one, mul_inv_cancel]
      exact Subgroup.one_mem _
  · rw [Subgroup.closure_le]
    rintro g ⟨l, rfl⟩
    exact Subgroup.subset_closure
      ⟨l, lastRay p, e, by simp [Submodule.mem_span_singleton_self], rfl⟩

end LevelStabilizerOne

section OrderCongruenceTwo

variable {p : ℕ} [Fact p.Prime]

private noncomputable def levelStabilizerOnePiMulEquiv
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    (List.Vector (Fin p) 1 → CongruenceQuotient (multiEgsGroup E) 1) ≃*
      Multiplicative (Fin p → ZMod p) where
  toFun f :=
    Multiplicative.ofAdd fun x : Fin p ↦
      (congruenceQuotientMultiEgsOneMulEquiv E (f ⟨[x], rfl⟩)).toAdd
  invFun v u :=
    (congruenceQuotientMultiEgsOneMulEquiv E).symm (Multiplicative.ofAdd (v.toAdd u.head))
  left_inv f := funext fun u ↦ by
    obtain ⟨x, u', rfl⟩ := List.Vector.exists_eq_cons u
    rw [Subsingleton.elim u' .nil]
    change (congruenceQuotientMultiEgsOneMulEquiv E).symm
        (Multiplicative.ofAdd
          (congruenceQuotientMultiEgsOneMulEquiv E (f ⟨[x], rfl⟩)).toAdd) =
      f (x ::ᵥ .nil)
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
    rfl
  right_inv v := Multiplicative.toAdd.injective <| funext fun x ↦ by
    change (congruenceQuotientMultiEgsOneMulEquiv E
        ((congruenceQuotientMultiEgsOneMulEquiv E).symm
          (Multiplicative.ofAdd (v.toAdd x)))).toAdd = v.toAdd x
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_mul' f₁ f₂ := Multiplicative.toAdd.injective <| funext fun x ↦ by
    change (congruenceQuotientMultiEgsOneMulEquiv E (f₁ ⟨[x], rfl⟩ * f₂ ⟨[x], rfl⟩)).toAdd =
      (congruenceQuotientMultiEgsOneMulEquiv E (f₁ ⟨[x], rfl⟩)).toAdd +
        (congruenceQuotientMultiEgsOneMulEquiv E (f₂ ⟨[x], rfl⟩)).toAdd
    rw [map_mul, toAdd_mul]

private noncomputable def levelStabilizerTwoToPiHom
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2 →*
      Multiplicative (Fin p → ZMod p) :=
  (levelStabilizerOnePiMulEquiv E).toMonoidHom.comp
    ((isSelfSimilar_multiEgsGroup E).congruenceQuotientStabilizerHom (show 1 ≤ 2 by omega))

private theorem levelStabilizerTwoToPiHom_injective
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Function.Injective (levelStabilizerTwoToPiHom E) :=
  (levelStabilizerOnePiMulEquiv E).injective.comp
    ((isSelfSimilar_multiEgsGroup E).congruenceQuotientStabilizerHom_injective
      (show 1 ≤ 2 by omega))

private theorem levelStabilizerTwoToPiHom_mk_apply
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p))
    (g : multiEgsGroup E)
    (hx : congruenceQuotientMk (multiEgsGroup E) 2 g ∈
      congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2)
    (x : Fin p) :
    (levelStabilizerTwoToPiHom E ⟨congruenceQuotientMk (multiEgsGroup E) 2 g, hx⟩).toAdd x =
      (congruenceQuotientMultiEgsOneMulEquiv E
        (congruenceQuotientMk (multiEgsGroup E) 1
          ⟨g.1.restrictLetter x,
            (isSelfSimilar_iff.mp (isSelfSimilar_multiEgsGroup E)) g.1 g.2 [x]⟩)).toAdd :=
  rfl

private theorem levelStabilizerTwoToPiHom_conj_directedAutomorphism
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p))
    (l j : Fin p) {e : Fin (p - 1) → ZMod p} (he : e ∈ E j) :
    let g : TreeAut (Fin p) :=
      rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹
    have hgK : g ∈ multiEgsGroup E :=
      Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val)
          (directedAutomorphism_mem_multiEgsGroup he))
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val))
    have hq :
        congruenceQuotientMk (multiEgsGroup E) 2 ⟨g, hgK⟩ ∈
          congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2 :=
      (mem_congruenceQuotientLevelStabilizer_mk_iff (show 1 ≤ 2 by omega)).mpr
        (mem_levelStabilizer_one_iff.mpr
          ⟨hgK, firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism l.val j e⟩)
    levelStabilizerTwoToPiHom E ⟨congruenceQuotientMk (multiEgsGroup E) 2 ⟨g, hgK⟩, hq⟩ =
      Multiplicative.ofAdd (cyclicZeroExtend (j + l) e) := by
  intro g hgK hq
  apply Multiplicative.toAdd.injective
  funext x
  rw [levelStabilizerTwoToPiHom_mk_apply, toAdd_ofAdd]
  by_cases hx : x = j + l
  · subst hx
    rw [cyclicZeroExtend_self]
    have hsec : g.restrictLetter (j + l) = directedAutomorphism j e := by
      have h := restrictLetter_conj_rootedCycle_pow_directedAutomorphism_self l.val j e
      rwa [Fin.cast_val_eq_self] at h
    have hone :
        congruenceQuotientMk (multiEgsGroup E) 1
            ⟨g.restrictLetter (j + l),
              (isSelfSimilar_iff.mp (isSelfSimilar_multiEgsGroup E)) g hgK [j + l]⟩ = 1 := by
      rw [congruenceQuotientMk_eq_one_iff]
      change g.restrictLetter (j + l) ∈ levelStabilizer (multiEgsGroup E) 1
      rw [hsec, mem_levelStabilizer_one_iff]
      exact ⟨directedAutomorphism_mem_multiEgsGroup he, firstLevelPerm_directedAutomorphism j e⟩
    rw [hone, map_one, toAdd_one]
  · rw [cyclicZeroExtend_of_ne hx]
    have hx' : x ≠ j + (l.val : Fin p) := by rwa [Fin.cast_val_eq_self]
    have hsec : g.restrictLetter x = rootedCycleZMod (e (cyclicShiftIdx hx')) :=
      restrictLetter_conj_rootedCycle_pow_directedAutomorphism_of_ne l.val hx' e
    have hsub :
        (⟨g.restrictLetter x,
            (isSelfSimilar_iff.mp (isSelfSimilar_multiEgsGroup E)) g hgK [x]⟩ :
            multiEgsGroup E) =
          ⟨rootedCycleZMod (e (cyclicShiftIdx hx')),
            rootedCycleZMod_mem_multiEgsGroup E (e (cyclicShiftIdx hx'))⟩ :=
      Subtype.ext hsec
    have hidx : cyclicShiftIdx hx' = cyclicShiftIdx hx := by ext; simp
    rw [hsub, congruenceQuotientMultiEgsOneMulEquiv_rootedCycleZMod, toAdd_ofAdd, hidx]

private theorem range_levelStabilizerTwoToPiHom
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    (levelStabilizerTwoToPiHom E).range =
      (Submodule.span (ZMod p)
        (⋃ j : Fin p,
          cyclicZeroExtendSet
            (E j : Set (Fin (p - 1) → ZMod p)))).toAddSubgroup.toSubgroup := by
  let U := Submodule.span (ZMod p)
    (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p)))
  let stLift :
      levelStabilizer (multiEgsGroup E) 1 →*
        congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2 :=
    { toFun := fun h ↦
        ⟨congruenceQuotientMk (multiEgsGroup E) 2
            ⟨h.1, (mem_levelStabilizer_one_iff.mp h.2).1⟩,
          (mem_congruenceQuotientLevelStabilizer_mk_iff (show 1 ≤ 2 by omega)).mpr h.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun h₁ h₂ ↦ Subtype.ext
        (map_mul (congruenceQuotientMk (multiEgsGroup E) 2)
          ⟨h₁.1, (mem_levelStabilizer_one_iff.mp h₁.2).1⟩
          ⟨h₂.1, (mem_levelStabilizer_one_iff.mp h₂.2).1⟩) }
  let θ := (levelStabilizerTwoToPiHom E).comp stLift
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨g, rfl⟩ := congruenceQuotientMk_surjective (multiEgsGroup E) 2 q
    have hg1 : g.1 ∈ levelStabilizer (multiEgsGroup E) 1 :=
      (mem_congruenceQuotientLevelStabilizer_mk_iff (show 1 ≤ 2 by omega)).mp hq
    have hθ_eq :
        levelStabilizerTwoToPiHom E ⟨congruenceQuotientMk (multiEgsGroup E) 2 g, hq⟩ =
          θ ⟨g.1, hg1⟩ :=
      congrArg (levelStabilizerTwoToPiHom E) (Subtype.ext rfl)
    rw [hθ_eq]
    let K₀ : Subgroup (TreeAut (Fin p)) :=
      (U.toAddSubgroup.toSubgroup.comap θ).map (levelStabilizer (multiEgsGroup E) 1).subtype
    have hle_K₀ : levelStabilizer (multiEgsGroup E) 1 ≤ K₀ := by
      rw [levelStabilizer_multiEgsGroup_one E, Subgroup.closure_le]
      rintro z ⟨l, j, e, he, rfl⟩
      have hz1 :
          rootedCycle p ^ l.val * directedAutomorphism j e * (rootedCycle p ^ l.val)⁻¹ ∈
            levelStabilizer (multiEgsGroup E) 1 :=
        mem_levelStabilizer_one_iff.mpr
          ⟨Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val)
              (directedAutomorphism_mem_multiEgsGroup he))
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) l.val)),
            firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism l.val j e⟩
      refine ⟨⟨_, hz1⟩, ?_, rfl⟩
      change (θ ⟨_, hz1⟩).toAdd ∈ U
      have hθz : θ ⟨_, hz1⟩ = Multiplicative.ofAdd (cyclicZeroExtend (j + l) e) :=
        levelStabilizerTwoToPiHom_conj_directedAutomorphism E l j he
      rw [hθz, toAdd_ofAdd]
      exact Submodule.subset_span
        (Set.mem_iUnion.mpr ⟨j, cyclicZeroExtend_mem_cyclicZeroExtendSet (j + l) he⟩)
    obtain ⟨h, hh, hval⟩ := hle_K₀ hg1
    have heq : h = ⟨g.1, hg1⟩ := Subtype.ext hval
    exact heq ▸ hh
  · intro y hy
    change y.toAdd ∈ U at hy
    rw [← ofAdd_toAdd y]
    refine Submodule.span_induction (p := fun v _ ↦
        Multiplicative.ofAdd v ∈ (levelStabilizerTwoToPiHom E).range)
      (fun v hv ↦ ?_)
      (by rw [ofAdd_zero]; exact Subgroup.one_mem _)
      (fun u v _ _ ihu ihv ↦ by rw [ofAdd_add]; exact Subgroup.mul_mem _ ihu ihv)
      (fun c v _ ih ↦ ?_) hy
    · obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp hv
      obtain ⟨m, e, he, rfl⟩ := mem_cyclicZeroExtendSet_iff.mp hvj
      let l : Fin p := m - j
      rw [← add_sub_cancel j m, ← levelStabilizerTwoToPiHom_conj_directedAutomorphism E l j he]
      exact MonoidHom.mem_range.mpr ⟨_, rfl⟩
    · have hsmul : c • v = c.val • v := by ext x; simp [nsmul_eq_mul]
      rw [hsmul, ofAdd_nsmul]
      exact Subgroup.pow_mem _ ih c.val

/-- Exact order of the depth-$2$ congruence quotient $K_2$ of `multiEgsGroup E` over a prime $p$:
$|K_2| = p^{t + 1}$, where $t$ is the $\mathbb{F}_p$-dimension of the subspace spanned by
$\bigcup_{j \in \mathrm{Fin}\,p} \overline{E_j}$. -/
theorem natCard_congruenceQuotient_multiEgsGroup_two
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Nat.card (CongruenceQuotient (multiEgsGroup E) 2) =
      p ^ (Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p)))) + 1) := by
  let U := Submodule.span (ZMod p)
    (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p)))
  have hmulEquiv :
      congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2 ≃* U.toAddSubgroup.toSubgroup :=
    (MonoidHom.ofInjective (levelStabilizerTwoToPiHom_injective E)).trans
      (MulEquiv.subgroupCongr (range_levelStabilizerTwoToPiHom E))
  let toSubmoduleEquiv : U.toAddSubgroup.toSubgroup ≃ U :=
    { toFun := fun x ↦ ⟨x.1.toAdd, x.2⟩
      invFun := fun u ↦ ⟨Multiplicative.ofAdd u.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardSt :
      Nat.card (congruenceQuotientLevelStabilizer (multiEgsGroup E) 1 2) =
        p ^ Module.finrank (ZMod p) U := by
    rw [Nat.card_congr hmulEquiv.toEquiv, Nat.card_congr toSubmoduleEquiv,
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := U), Nat.card_zmod]
  rw [card_congruenceQuotient_eq_mul_stabilizer (multiEgsGroup E) (show 1 ≤ 2 by omega),
    natCard_congruenceQuotient_multiEgsGroup_one, hcardSt, mul_comm, ← pow_succ]

/-- Order formula $|K_2| = p^{t + 1}$ for any subgroup $K = \mathrm{multiEgsGroup}\,E$. -/
theorem natCard_congruenceQuotient_two_of_eq_multiEgsGroup
    {K : Subgroup (TreeAut (Fin p))}
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hK : K = multiEgsGroup E) :
    Nat.card (CongruenceQuotient K 2) =
      p ^ (Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p)))) + 1) := by
  subst hK
  exact natCard_congruenceQuotient_multiEgsGroup_two E

end OrderCongruenceTwo

/-! ### 3. Depth-$2$ Exponent $p$ and Submultiplicative Upper Bound under Zero-Sum -/

section ZeroSumExponentBound

variable {p : ℕ} [Fact p.Prime]

/-- Under the zero-sum hypothesis $\sum_i e_i = 0$ for all $e \in E_j$, the $\mathbb{F}_p$-subspace
spanned by $\bigcup_j \overline{E_j}$ has dimension at most $p - 1$. -/
theorem finrank_span_cyclicZeroExtendSet_le_pred_of_sum_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) :
    Module.finrank (ZMod p)
      (Submodule.span (ZMod p)
        (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p)))) ≤ p - 1 := by
  let σ : (Fin p → ZMod p) →ₗ[ZMod p] ZMod p := ∑ x : Fin p, LinearMap.proj x
  have hle :
      Submodule.span (ZMod p)
          (⋃ j : Fin p, cyclicZeroExtendSet (E j : Set (Fin (p - 1) → ZMod p))) ≤
        LinearMap.ker σ := by
    rw [Submodule.span_le]
    intro v hv
    obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp hv
    obtain ⟨m, e, he, rfl⟩ := mem_cyclicZeroExtendSet_iff.mp hvj
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (∑ x : Fin p, LinearMap.proj x) (cyclicZeroExtend m e) = 0
    rw [LinearMap.sum_apply]
    change ∑ x : Fin p, cyclicZeroExtend m e x = 0
    rw [sum_cyclicZeroExtend, hsum j e he]
  have hrange : LinearMap.range σ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine LinearMap.mem_range.mpr ⟨fun x ↦ if x = 0 then c else 0, ?_⟩
    change (∑ x : Fin p, LinearMap.proj x) (fun x ↦ if x = 0 then c else 0) = c
    rw [LinearMap.sum_apply]
    simp
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker σ) = p - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker σ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  exact (Submodule.finrank_mono hle).trans_eq hker_dim

/-- Under the zero-sum hypothesis on $E$, the depth-$2$ congruence quotient $K_2$ of
`multiEgsGroup E` has order $|K_2| \le p^p$. -/
theorem natCard_congruenceQuotient_multiEgsGroup_two_le_pow_self
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) :
    Nat.card (CongruenceQuotient (multiEgsGroup E) 2) ≤ p ^ p := by
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have ht := finrank_span_cyclicZeroExtendSet_le_pred_of_sum_eq_zero hsum
  rw [natCard_congruenceQuotient_multiEgsGroup_two]
  exact Nat.pow_le_pow_right hpos (by omega)

/-- Under the zero-sum hypothesis on $E$, the depth-$2$ congruence quotient
$K_2 = \mathrm{CongruenceQuotient}\,(\mathrm{multiEgsGroup}\,E)\,2$ is a Philip Hall regular
$p$-group. -/
theorem isRegularPGroup_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) :
    Group.IsRegularPGroup p (CongruenceQuotient (multiEgsGroup E) 2) :=
  (isPGroup_congruenceQuotient_multiEgsGroup E 2).isRegularPGroup_of_natCard_le_pow_self
    (natCard_congruenceQuotient_multiEgsGroup_two_le_pow_self hsum)

private theorem exists_closure_pow_self_eq_one_congruenceQuotient_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (n : ℕ) :
    ∃ S : Set (CongruenceQuotient (multiEgsGroup E) n),
      Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, s ^ p = 1 := by
  let T₀ : Set (TreeAut (Fin p)) :=
    {rootedCycle p} ∪ ⋃ j : Fin p, (directedSubgroup j (E j) : Set (TreeAut (Fin p)))
  let T : Set (multiEgsGroup E) := { x | x.1 ∈ T₀ }
  have hT_top : Subgroup.closure T = ⊤ := by
    apply Subgroup.map_injective (multiEgsGroup E).subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, (multiEgsGroup E).range_subtype]
    have himg : (multiEgsGroup E).subtype '' T = T₀ := by
      ext g
      simp only [Set.mem_image, Subtype.exists, Subgroup.coe_subtype, exists_and_right,
        exists_eq_right, T]
      exact ⟨fun ⟨_, hg⟩ ↦ hg, fun hg ↦ ⟨multiEgsGroup_def E ▸ Subgroup.subset_closure hg, hg⟩⟩
    rw [himg, multiEgsGroup_def]
  refine ⟨congruenceQuotientMk (multiEgsGroup E) n '' T, ?_, ?_⟩
  · rw [← MonoidHom.map_closure, hT_top, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (congruenceQuotientMk_surjective (multiEgsGroup E) n)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow]
    have hx_pow : x.1 ^ p = 1 := by
      rcases hx with hx_a | hx_b
      · rw [Set.mem_singleton_iff.mp hx_a, rootedCycle_pow_self]
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx_b
        exact pow_self_eq_one_of_mem_directedSubgroup hj
    have hsub_pow : x ^ p = 1 := Subtype.ext hx_pow
    rw [hsub_pow, map_one]

/-- Under the zero-sum hypothesis on $E$, the depth-$2$ congruence quotient $K_2$ of
`multiEgsGroup E` has exact exponent $p$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) 2) = p := by
  have : Nontrivial (CongruenceQuotient (multiEgsGroup E) 2) := by
    refine ⟨congruenceQuotientMk (multiEgsGroup E) 2
        ⟨rootedCycle p, rootedCycle_mem_multiEgsGroup E⟩, 1, fun h ↦ ?_⟩
    have hmem2 : rootedCycle p ∈ levelStabilizer (multiEgsGroup E) 2 :=
      congruenceQuotientMk_eq_one_iff.mp h
    exact rootedCycle_notMem_levelStabilizer_one
      (levelStabilizer_antitone (multiEgsGroup E) (show 1 ≤ 2 by omega) hmem2)
  obtain ⟨S, hS_top, hS_pow⟩ :=
    exists_closure_pow_self_eq_one_congruenceQuotient_multiEgsGroup E 2
  exact (isRegularPGroup_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero
    hsum).exponent_eq_prime_of_closure (isPGroup_congruenceQuotient_multiEgsGroup E 2) hS_top hS_pow

/-- Under the zero-sum hypothesis on $E$, $\exp(K_n)$ divides $p^{\lfloor (n + 1) / 2 \rfloor}$ for
every $n \ge 1$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_dvd_of_sum_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) n) ∣ p ^ ((n + 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · exact absurd hn (by omega)
    · rw [show (1 + 1) / 2 = 1 from rfl, pow_one, exponent_congruenceQuotient_multiEgsGroup_one]
    · rw [show (2 + 1) / 2 = 1 from rfl, pow_one,
        exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero hsum]
    · have hdvd_step :=
        (isSelfSimilar_multiEgsGroup E).exponent_congruenceQuotient_add_dvd (m + 1) 2
      have hdvd_ih := ih (m + 1) (by omega) (by omega)
      rw [exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero hsum] at hdvd_step
      have hdiv : (m + 3 + 1) / 2 = (m + 1 + 1) / 2 + 1 := by omega
      rw [show m + 3 = (m + 1) + 2 by omega]
      refine hdvd_step.trans ?_
      rw [hdiv, pow_succ]
      exact Nat.mul_dvd_mul_right hdvd_ih p

/-- Under the zero-sum hypothesis on $E$, $\exp(K_n) \le p^{\lfloor (n + 1) / 2 \rfloor}$ for every
$n \ge 1$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_le_of_sum_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hsum : ∀ j : Fin p, ∀ e ∈ E j, ∑ i, e i = 0) {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) n) ≤ p ^ ((n + 1) / 2) :=
  Nat.le_of_dvd (Nat.pow_pos (Fact.out : p.Prime).pos)
    (exponent_congruenceQuotient_multiEgsGroup_dvd_of_sum_eq_zero hsum hn)

private theorem sum_eq_zero_multiGgsGroup_span_singleton {e : Fin (p - 1) → ZMod p}
    (he : ∑ i, e i = 0) :
    ∀ j : Fin p,
      ∀ v ∈ (if j = lastRay p then Submodule.span (ZMod p) {e} else ⊥ :
        Submodule (ZMod p) (Fin (p - 1) → ZMod p)),
      ∑ i, v i = 0 := by
  intro j v hv
  by_cases hj : j = lastRay p
  · subst hj
    simp only [↓reduceIte, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    change ∑ i : Fin (p - 1), c * e i = 0
    rw [← Finset.mul_sum, he, mul_zero]
  · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hv
    subst hv
    simp

/-- For any defining vector $e \in (\mathbb{F}_p)^{p-1}$ with $\sum_i e_i = 0$, the depth-$2$
congruence quotient $G_2$ of `ggsGroup e` has exact exponent $p$. -/
theorem exponent_congruenceQuotient_ggsGroup_two_of_sum_eq_zero {e : Fin (p - 1) → ZMod p}
    (he : ∑ i, e i = 0) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) 2) = p := by
  rw [← multiGgsGroup_span_singleton, multiGgsGroup_def]
  exact exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero
    (sum_eq_zero_multiGgsGroup_span_singleton he)

/-- For any defining vector $e \in (\mathbb{F}_p)^{p-1}$ with $\sum_i e_i = 0$ and every $n \ge 1$,
$\exp(G_n) \le p^{\lfloor (n + 1) / 2 \rfloor}$ for $G = \mathrm{ggsGroup}\,e$. -/
theorem exponent_congruenceQuotient_ggsGroup_le_of_sum_eq_zero {e : Fin (p - 1) → ZMod p}
    (he : ∑ i, e i = 0) {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) n) ≤ p ^ ((n + 1) / 2) := by
  rw [← multiGgsGroup_span_singleton, multiGgsGroup_def]
  exact exponent_congruenceQuotient_multiEgsGroup_le_of_sum_eq_zero
    (sum_eq_zero_multiGgsGroup_span_singleton he) hn

end ZeroSumExponentBound

end Papers.arxiv_2403_13715
