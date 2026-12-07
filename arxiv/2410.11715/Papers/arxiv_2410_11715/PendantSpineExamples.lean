module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.AsymptoticsAndInstances

/-!
# Pendant-Spine Weighted Graphs on $\mathbb{Z} \times \mathrm{Bool}$

This module constructs genuine infinite-diameter weighted pendant-spine graphs on
$\mathbb{Z} \times \mathrm{Bool}$ (spine edges of weight $1/4$ and length $1$, pendant leaf edges
of weight $W_k \ge 1/2$ and length $1 / \sqrt{2 W_k}$) with counting measure $m \equiv 1$,
establishing under standard Lean axioms:
- Global `IsIntrinsicPathMetric`, jump size $s = 1$, and infinite diameter `intrinsicDiam = ⊤`;
- Counting-measure ball volume bound $m(B_x(r)) \le 6 r$ for $r \ge 1$ and 1D pendant-spine
  Poincaré / Faber-Krahn inequality $FK(1, 1 / 576, 1)$ everywhere on $\mathbb{Z} \times
  \mathrm{Bool}$ for every leaf weight $W \ge 1 / 2$;
- Simultaneous forward $(G), (L), (V)$ and unconditional counting-measure and general-measure
  converse characterizations (`countingConvScaleA` and `generalConvScaleA`).

These graphs serve as the shared family underlying the exponential-degree and oscillating-$O(r^4)$
degree-growth counterexamples in `DegreeGrowthExamples`.

## Main declarations

- **Pendant-spine weights, edge lengths, and path metric**:
  `Papers.arxiv_2410_11715.intBoolWeight`, `Papers.arxiv_2410_11715.intBoolEdgeLen`,
  `Papers.arxiv_2410_11715.intBoolDist`, `Papers.arxiv_2410_11715.isGraphWeight_intBoolWeight`,
  `Papers.arxiv_2410_11715.isLocallyFiniteWeight_intBoolWeight`,
  `Papers.arxiv_2410_11715.weightedDegree_intBoolWeight_false`,
  `Papers.arxiv_2410_11715.weightedDegree_intBoolWeight_true`,
  `Papers.arxiv_2410_11715.weightedDegree_intBoolWeight_le`,
  `Papers.arxiv_2410_11715.connected_supportGraph_intBoolWeight`,
  `Papers.arxiv_2410_11715.intBoolDist_false_false`,
  `Papers.arxiv_2410_11715.isIntrinsicPathMetric_intBool`,
  `Papers.arxiv_2410_11715.jumpSize_intBool_eq_one`,
  `Papers.arxiv_2410_11715.intrinsicDiam_intBool_eq_top`.
- **Ball volume, Poincaré, Faber-Krahn, and global characterization**:
  `Papers.arxiv_2410_11715.mem_intrinsicBall_intBool_false`,
  `Papers.arxiv_2410_11715.abs_fst_le_of_mem_intBool_ball`,
  `Papers.arxiv_2410_11715.subsetMeasure_intBoolDist_ball_counting_le`,
  `Papers.arxiv_2410_11715.dirichletEigenvalue_intBool_ge_of_finite`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_intBool_counting`,
  `Papers.arxiv_2410_11715.intBool_counting_and_general_characterization`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Pendant-Spine Graphs on $\mathbb{Z} \times \mathrm{Bool}$ -/

section PendantSpineGraph

/-- Edge weight on $\mathbb{Z} \times \mathrm{Bool}$: weight $1/4$ on spine edges
$\{(k, \mathrm{false}), (k \pm 1, \mathrm{false})\}$ and weight $W(k)$ on pendant leaf edges
$\{(k, \mathrm{false}), (k, \mathrm{true})\}$. -/
noncomputable def intBoolWeight (W : ℤ → ℝ) (x y : ℤ × Bool) : ℝ :=
  if x.2 = false ∧ y.2 = false ∧ |x.1 - y.1| = 1 then 1 / 4
  else if x.1 = y.1 ∧ x.2 ≠ y.2 then W x.1
  else 0

lemma intBoolWeight_def (W : ℤ → ℝ) (x y : ℤ × Bool) :
    intBoolWeight W x y =
      if x.2 = false ∧ y.2 = false ∧ |x.1 - y.1| = 1 then 1 / 4
      else if x.1 = y.1 ∧ x.2 ≠ y.2 then W x.1
      else 0 := by
  unfold intBoolWeight; rfl

private def intBoolNbrs : ℤ × Bool → Finset (ℤ × Bool)
  | (k, false) => {(k - 1, false), (k + 1, false), (k, true)}
  | (k, true) => {(k, false)}

private lemma intBoolWeight_eq_zero_of_notMem (W : ℤ → ℝ) (x y : ℤ × Bool)
    (hy : y ∉ intBoolNbrs x) : intBoolWeight W x y = 0 := by
  by_contra hne
  apply hy
  rcases x with ⟨j, b⟩
  rcases y with ⟨k, c⟩
  rw [intBoolWeight_def] at hne
  split_ifs at hne with h1 h2
  · rcases h1 with ⟨rfl, rfl, hab⟩
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hab
    simp only [intBoolNbrs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.false_eq_true, and_true, and_false, or_false]
    rcases hab with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases h2 with ⟨rfl, hbc⟩
    dsimp only at hbc
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · simp [intBoolNbrs]
    · simp [intBoolNbrs]
    · exact False.elim (hbc rfl)
  · exact False.elim (hne rfl)

/-- `intBoolWeight W` is a valid symmetric locally summable graph weight whenever $W \ge 1 / 2$. -/
theorem isGraphWeight_intBoolWeight {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    IsGraphWeight (intBoolWeight W) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [intBoolWeight_def]
    split_ifs
    · norm_num
    · linarith [hW x.1]
    · exact le_rfl
  · rw [intBoolWeight_def, intBoolWeight_def]
    by_cases h1 : x.2 = false ∧ y.2 = false ∧ |x.1 - y.1| = 1
    · have h1' : y.2 = false ∧ x.2 = false ∧ |y.1 - x.1| = 1 :=
        ⟨h1.2.1, h1.1, by rw [abs_sub_comm]; exact h1.2.2⟩
      split_ifs
      rfl
    · have h1' : ¬(y.2 = false ∧ x.2 = false ∧ |y.1 - x.1| = 1) := fun h ↦
        h1 ⟨h.2.1, h.1, by rw [abs_sub_comm]; exact h.2.2⟩
      by_cases h2 : x.1 = y.1 ∧ x.2 ≠ y.2
      · have h2' : y.1 = x.1 ∧ y.2 ≠ x.2 := ⟨h2.1.symm, h2.2.symm⟩
        split_ifs
        exact congrArg W h2.1
      · have h2' : ¬(y.1 = x.1 ∧ y.2 ≠ x.2) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
        split_ifs
        rfl
  · rw [intBoolWeight_def]
    split_ifs with h1 h2
    · exfalso; rw [sub_self, abs_zero] at h1; omega
    · exact False.elim (h2.2 rfl)
    · rfl
  · exact summable_of_ne_finset_zero (intBoolWeight_eq_zero_of_notMem W x)

/-- `intBoolWeight W` is locally finite for any leaf weight $W$. -/
theorem isLocallyFiniteWeight_intBoolWeight (W : ℤ → ℝ) :
    IsLocallyFiniteWeight (intBoolWeight W) := fun x ↦
  (intBoolNbrs x).finite_toSet.subset fun y hy ↦ Finset.mem_coe.mpr
    (by by_contra h; exact hy (intBoolWeight_eq_zero_of_notMem W x y h))

private lemma intBoolWeight_spine_left (W : ℤ → ℝ) (k : ℤ) :
    intBoolWeight W (k, false) (k - 1, false) = 1 / 4 := by
  rw [intBoolWeight_def]
  have h : (k, false).2 = false ∧ (k - 1, false).2 = false ∧
      |(k, false).1 - (k - 1, false).1| = 1 :=
    ⟨rfl, rfl, by dsimp; rw [show k - (k - 1) = 1 by ring]; norm_num⟩
  split_ifs
  rfl

private lemma intBoolWeight_spine_right (W : ℤ → ℝ) (k : ℤ) :
    intBoolWeight W (k, false) (k + 1, false) = 1 / 4 := by
  rw [intBoolWeight_def]
  have h : (k, false).2 = false ∧ (k + 1, false).2 = false ∧
      |(k, false).1 - (k + 1, false).1| = 1 :=
    ⟨rfl, rfl, by dsimp; rw [show k - (k + 1) = -1 by ring]; norm_num⟩
  split_ifs
  rfl

private lemma intBoolWeight_pendant_ft (W : ℤ → ℝ) (k : ℤ) :
    intBoolWeight W (k, false) (k, true) = W k := by
  rw [intBoolWeight_def,
    ite_eq_right (fun h ↦ Bool.false_ne_true h.2.1.symm),
    ite_eq_left ⟨rfl, Bool.false_ne_true⟩]

private lemma intBoolWeight_pendant_tf (W : ℤ → ℝ) (k : ℤ) :
    intBoolWeight W (k, true) (k, false) = W k := by
  rw [intBoolWeight_def,
    ite_eq_right (fun h ↦ Bool.false_ne_true h.1.symm),
    ite_eq_left ⟨rfl, Bool.false_ne_true.symm⟩]

/-- Weighted degree on the spine: $\deg_b(k, \mathrm{false}) = W(k) + 1 / 2$. -/
theorem weightedDegree_intBoolWeight_false (W : ℤ → ℝ) (k : ℤ) :
    weightedDegree (intBoolWeight W) (k, false) = W k + 1 / 2 := by
  rw [weightedDegree_def, tsum_eq_sum (intBoolWeight_eq_zero_of_notMem W (k, false))]
  dsimp only [intBoolNbrs]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.false_eq_true, and_false, or_false]; omega),
    Finset.sum_insert (by
      simp only [Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false,
        not_false_eq_true]),
    Finset.sum_singleton, intBoolWeight_spine_left, intBoolWeight_spine_right,
    intBoolWeight_pendant_ft]
  ring

/-- Weighted degree on a pendant leaf: $\deg_b(k, \mathrm{true}) = W(k)$. -/
theorem weightedDegree_intBoolWeight_true (W : ℤ → ℝ) (k : ℤ) :
    weightedDegree (intBoolWeight W) (k, true) = W k := by
  rw [weightedDegree_def, tsum_eq_sum (intBoolWeight_eq_zero_of_notMem W (k, true))]
  dsimp only [intBoolNbrs]
  rw [Finset.sum_singleton, intBoolWeight_pendant_tf]

/-- Upper bound $\deg_b(x) \le W(x_1) + 1 / 2$ for every $x \in \mathbb{Z} \times \mathrm{Bool}$. -/
lemma weightedDegree_intBoolWeight_le {W : ℤ → ℝ} (x : ℤ × Bool) :
    weightedDegree (intBoolWeight W) x ≤ W x.1 + 1 / 2 := by
  rcases x with ⟨k, b⟩
  cases b
  · rw [weightedDegree_intBoolWeight_false]
  · rw [weightedDegree_intBoolWeight_true]; linarith

/-- Intrinsic edge lengths on `intBoolWeight W`: spine edges have length $1$ and pendant leaf
edges have length $(2 W(k))^{-1/2} \le 1$. -/
noncomputable def intBoolEdgeLen (W : ℤ → ℝ) (x y : ℤ × Bool) : ℝ :=
  if x.1 = y.1 then 1 / Real.sqrt (2 * W x.1) else 1

lemma intBoolEdgeLen_def (W : ℤ → ℝ) (x y : ℤ × Bool) :
    intBoolEdgeLen W x y = if x.1 = y.1 then 1 / Real.sqrt (2 * W x.1) else 1 := by
  unfold intBoolEdgeLen; rfl

lemma intBoolEdgeLen_pos {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (x y : ℤ × Bool) :
    0 < intBoolEdgeLen W x y := by
  rw [intBoolEdgeLen_def]
  split_ifs
  · have h2W : 0 < 2 * W x.1 := by linarith [hW x.1]
    exact div_pos one_pos (Real.sqrt_pos.mpr h2W)
  · exact one_pos

lemma intBoolEdgeLen_le_one {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (x y : ℤ × Bool) :
    intBoolEdgeLen W x y ≤ 1 := by
  rw [intBoolEdgeLen_def]
  split_ifs
  · have h2W : 1 ≤ 2 * W x.1 := by linarith [hW x.1]
    exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr h2W) (Real.sqrt_nonneg _)
  · exact le_rfl

lemma isPosEdgeWeight_intBoolEdgeLen {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).IsPosEdgeWeight
      (intBoolEdgeLen W) :=
  ⟨fun x y _ ↦ intBoolEdgeLen_pos hW x y, fun x y ↦ by
    rw [intBoolEdgeLen_def, intBoolEdgeLen_def]
    by_cases hxy : x.1 = y.1
    · rw [hxy]
    · have hyx : y.1 ≠ x.1 := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]⟩

private lemma exists_intBoolSpineWalk {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (j : ℤ) (d : ℕ) :
    ∃ p : (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).Walk
        (j, false) (j + d, false),
      p.weight (intBoolEdgeLen W) = d := by
  induction d with
  | zero => rw [Nat.cast_zero, add_zero]; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := ih
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hadj : (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).Adj
        (j + d, false) (j + d + 1, false) := by
      rw [supportGraph_adj, show j + (d : ℤ) + 1 = (j + (d : ℤ)) + 1 by ring,
        intBoolWeight_spine_right]
      norm_num
    have hw : intBoolEdgeLen W (j + d, false) (j + d + 1, false) = 1 := by
      rw [intBoolEdgeLen_def]; split_ifs with h
      · dsimp at h; omega
      · rfl
    exact ⟨p.concat hadj, by
      rw [SimpleGraph.Walk.weight_concat, hp, hw, Nat.cast_add, Nat.cast_one]⟩

/-- The support graph of `intBoolWeight W` is connected whenever $W \ge 1 / 2$. -/
theorem connected_supportGraph_intBoolWeight {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).Connected := by
  let G := supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)
  have hspine : ∀ j k : ℤ, G.Reachable (j, false) (k, false) := fun j k ↦ by
    rcases le_total j k with hjk | hkj
    · obtain ⟨p, _⟩ := exists_intBoolSpineWalk hW j (k - j).toNat
      exact (Prod.ext (by omega) rfl : (j + ((k - j).toNat : ℤ), false) = (k, false)) ▸ ⟨p⟩
    · obtain ⟨p, _⟩ := exists_intBoolSpineWalk hW k (j - k).toNat
      exact (Prod.ext (by omega) rfl : (k + ((j - k).toNat : ℤ), false) = (j, false)) ▸
        ⟨p.reverse⟩
  have hleaf : ∀ k : ℤ, G.Adj (k, true) (k, false) := fun k ↦ by
    rw [supportGraph_adj, intBoolWeight_pendant_tf]
    linarith [hW k]
  refine ⟨fun x y ↦ ?_⟩
  have hx : G.Reachable x (x.1, false) := by
    cases hb : x.2
    · exact (Prod.eta x ▸ hb ▸ SimpleGraph.Reachable.refl _)
    · exact (show (x.1, true) = x from Prod.ext rfl hb.symm) ▸ ⟨(hleaf x.1).toWalk⟩
  have hy : G.Reachable (y.1, false) y := by
    cases hb : y.2
    · exact (Prod.eta y ▸ hb ▸ SimpleGraph.Reachable.refl _)
    · exact (show (y.1, true) = y from Prod.ext rfl hb.symm) ▸ ⟨(hleaf y.1).symm.toWalk⟩
  exact (hx.trans (hspine x.1 y.1)).trans hy

/-- Walk shortest-path intrinsic metric on `intBoolWeight W`. -/
noncomputable def intBoolDist (W : ℤ → ℝ) (hW : ∀ k, 1 / 2 ≤ W k) :
    (ℤ × Bool) → (ℤ × Bool) → ℝ :=
  (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).weightedDist
    (intBoolEdgeLen W)

lemma intBoolDist_def (W : ℤ → ℝ) (hW : ∀ k, 1 / 2 ≤ W k) :
    intBoolDist W hW =
      (supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)).weightedDist
        (intBoolEdgeLen W) := by
  unfold intBoolDist; rfl

/-- Projection lower bound $|x_1 - y_1| \le \rho(x, y)$ along `intBoolDist W hW`. -/
lemma abs_fst_sub_le_intBoolDist {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (x y : ℤ × Bool) :
    |(x.1 : ℝ) - (y.1 : ℝ)| ≤ intBoolDist W hW x y := by
  let G := supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)
  have hlow : ∀ {u v : ℤ × Bool} (p : G.Walk u v),
      |(u.1 : ℝ) - (v.1 : ℝ)| ≤ p.weight (intBoolEdgeLen W) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.Walk.weight_cons]
      have hstep : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ intBoolEdgeLen W a b := by
        rw [supportGraph_adj, intBoolWeight_def] at hadj
        by_cases h1 : a.2 = false ∧ b.2 = false ∧ |a.1 - b.1| = 1
        · have hne : a.1 ≠ b.1 := fun heq ↦ by rw [heq, sub_self, abs_zero] at h1; omega
          have hlen : intBoolEdgeLen W a b = 1 := by
            rw [intBoolEdgeLen_def]; split_ifs with hc
            · exact False.elim (hne hc)
            · rfl
          have hab_r : |(a.1 : ℝ) - (b.1 : ℝ)| = 1 := by exact_mod_cast h1.2.2
          rw [hlen, hab_r]
        · rw [intBoolEdgeLen_def]
          by_cases heq : a.1 = b.1
          · simp only [heq, ↓reduceIte, sub_self, abs_zero]
            exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
          · have h2 : ¬(a.1 = b.1 ∧ a.2 ≠ b.2) := fun h ↦ heq h.1
            simp only [h1, h2, ↓reduceIte] at hadj
            exact absurd hadj (lt_irrefl 0)
      calc |(a.1 : ℝ) - (c.1 : ℝ)|
          ≤ |(a.1 : ℝ) - (b.1 : ℝ)| + |(b.1 : ℝ) - (c.1 : ℝ)| := abs_sub_le _ _ _
        _ ≤ intBoolEdgeLen W a b + q.weight (intBoolEdgeLen W) := add_le_add hstep ih
  obtain ⟨p⟩ := connected_supportGraph_intBoolWeight hW x y
  rw [intBoolDist_def, SimpleGraph.weightedDist_def]
  exact le_csInf ⟨p.weight (intBoolEdgeLen W), p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ hlow q

/-- Exact spine distance $\rho((j, \mathrm{false}), (k, \mathrm{false})) = |j - k|$. -/
lemma intBoolDist_false_false {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (j k : ℤ) :
    intBoolDist W hW (j, false) (k, false) = |(j : ℝ) - (k : ℝ)| := by
  let G := supportGraph (intBoolWeight W) (isGraphWeight_intBoolWeight hW)
  refine le_antisymm ?_ (abs_fst_sub_le_intBoolDist hW (j, false) (k, false))
  rcases le_total j k with hjk | hkj
  · let d : ℕ := (k - j).toNat
    have hk : (j + (d : ℤ), false) = (k, false) :=
      Prod.ext (by dsimp [d]; omega) rfl
    obtain ⟨p, hp⟩ := exists_intBoolSpineWalk hW j d
    rw [intBoolDist_def, ← hk]
    refine (G.weightedDist_le_weight (fun _ _ h ↦ (intBoolEdgeLen_pos hW _ _).le) p).trans ?_
    rw [hp]
    have hj_k : |(j : ℝ) - ((j : ℝ) + (d : ℝ))| = (d : ℝ) := by
      rw [show (j : ℝ) - ((j : ℝ) + (d : ℝ)) = -(d : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg d)]
    have hk_eq : (k : ℝ) = (j : ℝ) + (d : ℝ) := by
      exact_mod_cast (by dsimp [d]; omega : k = j + (d : ℤ))
    rw [hk_eq, hj_k]
  · let d : ℕ := (j - k).toNat
    have hj : (k + (d : ℤ), false) = (j, false) :=
      Prod.ext (by dsimp [d]; omega) rfl
    obtain ⟨p, hp⟩ := exists_intBoolSpineWalk hW k d
    rw [intBoolDist_def, G.weightedDist_symm (isPosEdgeWeight_intBoolEdgeLen hW).symm, ← hj]
    refine (G.weightedDist_le_weight (fun _ _ h ↦ (intBoolEdgeLen_pos hW _ _).le) p).trans ?_
    rw [hp]
    have hj_k : |(k + (d : ℝ)) - (k : ℝ)| = (d : ℝ) := by
      rw [show (k : ℝ) + (d : ℝ) - (k : ℝ) = (d : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg d)]
    have hj_eq : (j : ℝ) = (k : ℝ) + (d : ℝ) := by
      exact_mod_cast (by dsimp [d]; omega : j = k + (d : ℤ))
    rw [hj_eq, hj_k]

/-- Global standing `IsIntrinsicPathMetric` proof for `(ℤ × Bool, intBoolWeight W, 1)`. -/
theorem isIntrinsicPathMetric_intBool {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    IsIntrinsicPathMetric (intBoolWeight W) (fun _ ↦ 1) (intBoolDist W hW) := by
  have hb := isGraphWeight_intBoolWeight hW
  have hfin := isLocallyFiniteWeight_intBoolWeight W
  have hconn := connected_supportGraph_intBoolWeight hW
  have hw := isPosEdgeWeight_intBoolEdgeLen hW
  have hsum_le : ∀ x : ℤ × Bool,
      ∑' y, intBoolWeight W x y * (intBoolEdgeLen W x y) ^ 2 ≤ 1 := fun x ↦ by
    rw [tsum_eq_sum (s := intBoolNbrs x) fun y hy ↦ by
      rw [intBoolWeight_eq_zero_of_notMem W x y hy, zero_mul]]
    rcases x with ⟨k, b⟩
    have h2W : 0 < 2 * W k := by linarith [hW k]
    have hsq : (1 / Real.sqrt (2 * W k)) ^ 2 = 1 / (2 * W k) := by
      rw [div_pow, one_pow, Real.sq_sqrt h2W.le]
    cases b
    · dsimp only [intBoolNbrs]
      rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.false_eq_true, and_false, or_false]; omega),
        Finset.sum_insert (by
          simp only [Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false,
            not_false_eq_true]),
        Finset.sum_singleton]
      rw [intBoolWeight_spine_left, intBoolWeight_spine_right, intBoolWeight_pendant_ft]
      have hl1 : intBoolEdgeLen W (k, false) (k - 1, false) = 1 := by
        rw [intBoolEdgeLen_def]
        have hne : (k, false).1 ≠ (k - 1, false).1 := by dsimp; omega
        simp only [hne, ↓reduceIte]
      have hl2 : intBoolEdgeLen W (k, false) (k + 1, false) = 1 := by
        rw [intBoolEdgeLen_def]
        have hne : (k, false).1 ≠ (k + 1, false).1 := by dsimp; omega
        simp only [hne, ↓reduceIte]
      have hl3 : intBoolEdgeLen W (k, false) (k, true) = 1 / Real.sqrt (2 * W k) := by
        rw [intBoolEdgeLen_def]; simp only [↓reduceIte]
      rw [hl1, hl2, hl3, hsq]
      have hW_ne : W k ≠ 0 := by linarith [hW k]
      have hmid : W k * (1 / (2 * W k)) = 1 / 2 := by field_simp [hW_ne]
      linarith [hmid]
    · dsimp only [intBoolNbrs]
      rw [Finset.sum_singleton, intBoolWeight_pendant_tf]
      have hl3 : intBoolEdgeLen W (k, true) (k, false) = 1 / Real.sqrt (2 * W k) := by
        rw [intBoolEdgeLen_def]; simp only [↓reduceIte]
      rw [hl3, hsq]
      have hW_ne : W k ≠ 0 := by linarith [hW k]
      have hmid : W k * (1 / (2 * W k)) = 1 / 2 := by field_simp [hW_ne]
      linarith [hmid]
  have hintr := isIntrinsicPseudometric_weightedDist_of_locallyFinite hb hfin hconn hw hsum_le
  have hballs : ∀ (x : ℤ × Bool) (r : ℝ), (intrinsicBall (intBoolDist W hW) x r).Finite := by
    intro x r
    let N : ℕ := Nat.floor (max r 0)
    let F : Finset (ℤ × Bool) := (Finset.Icc (x.1 - (N : ℤ)) (x.1 + (N : ℤ))) ×ˢ Finset.univ
    refine F.finite_toSet.subset fun y hy ↦ ?_
    rw [mem_intrinsicBall] at hy
    have hfst : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ max r 0 :=
      (abs_fst_sub_le_intBoolDist hW x y).trans (hy.trans (le_max_left r 0))
    have hlt : |(x.1 : ℝ) - (y.1 : ℝ)| < ((N + 1 : ℕ) : ℝ) :=
      hfst.trans_lt (by simpa [N] using Nat.lt_floor_add_one (max r 0))
    have hlt_z : |x.1 - y.1| < ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [abs_lt] at hlt_z
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩)
  have hjump : HasFiniteJumpSize (intBoolWeight W) (intBoolDist W hW) := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, y, hxy, rfl⟩
    have hadj : (supportGraph (intBoolWeight W) hb).Adj x y := hxy
    exact ((supportGraph (intBoolWeight W) hb).weightedDist_adj_le
      (fun _ _ h ↦ (intBoolEdgeLen_pos hW _ _).le) hadj).trans (intBoolEdgeLen_le_one hW x y)
  exact ⟨hb, hfin, isVertexMeasure_const one_pos, hintr, hballs, hjump,
    ⟨hconn, intBoolEdgeLen W, hw, rfl⟩⟩

/-- Exact jump size $s(b, \rho) = 1$ on `intBoolWeight W`. -/
theorem jumpSize_intBool_eq_one {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    jumpSize (intBoolWeight W) (intBoolDist W hW) = 1 := by
  have hG := isIntrinsicPathMetric_intBool hW
  refine le_antisymm ?_ ?_
  · rw [jumpSize_le_iff hG.hjump zero_le_one]
    intro x y hxy
    have hadj : (supportGraph (intBoolWeight W) hG.hb).Adj x y := hxy
    exact ((supportGraph (intBoolWeight W) hG.hb).weightedDist_adj_le
      (fun _ _ h ↦ (intBoolEdgeLen_pos hW _ _).le) hadj).trans (intBoolEdgeLen_le_one hW x y)
  · have h01 : 0 < intBoolWeight W (0, false) (1, false) := by
      rw [show (1 : ℤ) = 0 + 1 by ring, intBoolWeight_spine_right]; norm_num
    have hd : 1 ≤ intBoolDist W hW (0, false) (1, false) := by
      simpa using abs_fst_sub_le_intBoolDist hW (0, false) (1, false)
    exact hd.trans (le_jumpSize_of_pos_weight hG.hjump h01)

/-- Infinite diameter $\mathrm{diam}_\rho(\mathbb{Z} \times \mathrm{Bool}) = \top$ for
`intBoolDist W hW`. -/
theorem intrinsicDiam_intBool_eq_top {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    intrinsicDiam (intBoolDist W hW) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun k : ℕ ↦ ?_
  have hd : intBoolDist W hW (0, false) ((k : ℤ), false) = (k : ℝ) := by
    rw [intBoolDist_false_false]
    simp [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  calc (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (by simp)
    _ = ENNReal.ofReal (intBoolDist W hW (0, false) ((k : ℤ), false)) := by rw [hd]
    _ ≤ intrinsicDiam (intBoolDist W hW) := ofReal_le_intrinsicDiam _ _ _

/-- Exact ball membership characterization for `(k, false)` around `(0, false)`. -/
lemma mem_intrinsicBall_intBool_false {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) (k : ℤ) {r : ℝ} :
    (k, false) ∈ intrinsicBall (intBoolDist W hW) (0, false) r ↔ |(k : ℝ)| ≤ r := by
  rw [mem_intrinsicBall, intBoolDist_false_false]; simp

/-- Projection radius bound $|o_1 - x_1| \le r$ for every $x \in B_{(o_1, \mathrm{false})}(r)$. -/
lemma abs_fst_le_of_mem_intBool_ball {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) {o_k : ℤ} {r : ℝ}
    {x : ℤ × Bool} (hx : x ∈ intrinsicBall (intBoolDist W hW) (o_k, false) r) :
    |(o_k : ℝ) - (x.1 : ℝ)| ≤ r :=
  (abs_fst_sub_le_intBoolDist hW (o_k, false) x).trans (mem_intrinsicBall.mp hx)

/-- Counting-measure ball volume upper bound $m(B_x(r)) \le 6 r$ for $r \ge 1$. -/
theorem subsetMeasure_intBoolDist_ball_counting_le {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k)
    (x : ℤ × Bool) {r : ℝ} (hr : 1 ≤ r) :
    subsetMeasure (fun _ ↦ 1) (intrinsicBall (intBoolDist W hW) x r) ≤ 6 * r := by
  have hG := isIntrinsicPathMetric_intBool hW
  let k : ℕ := (Int.floor r).toNat
  have hk_floor : (k : ℤ) = Int.floor r := by
    have h1 : (1 : ℤ) ≤ Int.floor r := Int.le_floor.mpr (by exact_mod_cast hr)
    omega
  have hk_le_r : (k : ℝ) ≤ r := by
    have hle : ((Int.floor r : ℤ) : ℝ) ≤ r := Int.floor_le r
    rwa [← hk_floor] at hle
  let F : Finset (ℤ × Bool) := (Finset.Icc (x.1 - (k : ℤ)) (x.1 + (k : ℤ))) ×ˢ Finset.univ
  have hsub : intrinsicBall (intBoolDist W hW) x r ⊆ (F : Set (ℤ × Bool)) := fun y hy ↦ by
    rw [mem_intrinsicBall] at hy
    have hreal : ((|x.1 - y.1| : ℤ) : ℝ) ≤ r := by
      simpa [Int.cast_abs] using (abs_fst_sub_le_intBoolDist hW x y).trans hy
    have hint : |x.1 - y.1| ≤ (k : ℤ) := hk_floor.symm ▸ Int.le_floor.mpr hreal
    rw [abs_le] at hint
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩)
  have hmeasF : subsetMeasure (fun _ ↦ (1 : ℝ)) (F : Set (ℤ × Bool)) = 2 * (2 * (k : ℝ) + 1) := by
    rw [subsetMeasure_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [F]; rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
    have hcard : (x.1 + (k : ℤ) + 1 - (x.1 - (k : ℤ))).toNat = 2 * k + 1 := by omega
    rw [hcard]; push_cast; ring
  exact (subsetMeasure_mono_of_finite (fun _ ↦ zero_le_one) F.finite_toSet hsub).trans
    (hmeasF ▸ by linarith only [hr, hk_le_r])

/-- **1D pendant-spine Poincaré lower bound**: for every nonempty finite subset
$U \subset \mathbb{Z} \times \mathrm{Bool}$ and $W \ge 1 / 2$,
$\lambda(U) \ge 1 / (16 \, m(U)^2)$. -/
theorem dirichletEigenvalue_intBool_ge_of_finite {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k)
    {U : Set (ℤ × Bool)} (hU : U.Nonempty) (hUfin : U.Finite) :
    1 / (16 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) ≤
      dirichletEigenvalue (intBoolWeight W) (fun _ ↦ 1) U := by
  let b := intBoolWeight W
  have hb := isGraphWeight_intBoolWeight hW
  let S : Finset (ℤ × Bool) := hUfin.toFinset
  have hS_coe : (S : Set (ℤ × Bool)) = U := hUfin.coe_toFinset
  have hmU : subsetMeasure (fun _ ↦ 1) U = (S.card : ℝ) := by
    rw [← hS_coe, subsetMeasure_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS_ne : S.Nonempty := Finset.coe_nonempty.mp (hS_coe.symm ▸ hU)
  have hN_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hN_ge_1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS_ne
  let P : Finset ℤ := S.image Prod.fst
  have hP_le : (P.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
  rw [hmU]
  change 1 / (16 * (S.card : ℝ) ^ 2) ≤ dirichletEigenvalue b (fun _ ↦ 1) U
  refine le_dirichletEigenvalue (fun _ ↦ zero_lt_one) hU fun φ hsupp ↦ ?_
  have hφ_supp : φ.support ⊆ S := Finset.coe_subset.mp (hsupp.trans_eq hS_coe.symm)
  have htsum_eq : 2 * schrodingerForm b 0 φ =
      ∑' p : (ℤ × Bool) × (ℤ × Bool), b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
    rw [schrodingerForm_zero_pot_eq]; ring
  have hsum_bd : Summable (fun p : (ℤ × Bool) × (ℤ × Bool) ↦
      b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b φ) φ).congr fun p ↦ by ring
  have hpt_spine : ∀ z ∈ P, (φ (z, false)) ^ 2 ≤ 4 * (S.card : ℝ) * schrodingerForm b 0 φ := by
    intro z _
    let T : Finset ℤ := (Finset.range (P.card + 1)).image (fun i : ℕ ↦ z + (i : ℤ))
    have hinj : Function.Injective (fun i : ℕ ↦ z + (i : ℤ)) :=
      fun _ _ hab ↦ Int.natCast_inj.mp (add_left_cancel hab)
    have hT_card : P.card < T.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
    obtain ⟨w, hwT, hwP⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
    obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hwT
    have hφk : φ (z + (k : ℤ), false) = 0 := by
      refine Finsupp.notMem_support_iff.mp fun hk ↦ hwP ?_
      exact Finset.mem_image.mpr ⟨(z + (k : ℤ), false), hφ_supp hk, rfl⟩
    have htele : φ (z, false) =
        ∑ i ∈ Finset.range k, (φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false)) := by
      have ht := Finset.sum_range_sub' (fun i : ℕ ↦ φ (z + (i : ℤ), false)) k
      simp only [Nat.cast_zero, add_zero, hφk, sub_zero, Nat.cast_add, Nat.cast_one] at ht
      exact ht.symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ))
      (fun i ↦ φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    rw [← htele] at hcs
    let f1 : ℕ → (ℤ × Bool) × (ℤ × Bool) :=
      fun i ↦ ((z + (i : ℤ), false), (z + ((i : ℤ) + 1), false))
    let f2 : ℕ → (ℤ × Bool) × (ℤ × Bool) :=
      fun i ↦ ((z + ((i : ℤ) + 1), false), (z + (i : ℤ), false))
    have hf1 : Function.Injective f1 := fun a c hac ↦ by
      have := congrArg (fun p : (ℤ × Bool) × (ℤ × Bool) ↦ p.1.1) hac; dsimp [f1] at this; omega
    have hf2 : Function.Injective f2 := fun a c hac ↦ by
      have := congrArg (fun p : (ℤ × Bool) × (ℤ × Bool) ↦ p.1.1) hac; dsimp [f2] at this; omega
    let E1 := (Finset.range k).image f1
    let E2 := (Finset.range k).image f2
    have hdisj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, hc⟩ := Finset.mem_image.mp hp2
      have h1 := congrArg (fun q : (ℤ × Bool) × (ℤ × Bool) ↦ q.1.1) hc
      have h2 := congrArg (fun q : (ℤ × Bool) × (ℤ × Bool) ↦ q.2.1) hc
      dsimp only [f1, f2] at h1 h2; omega
    have hE_le := hsum_bd.sum_le_tsum (E1 ∪ E2) fun p _ ↦
      mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    have hsum1 : ∑ p ∈ E1, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        (1 / 4) * ∑ i ∈ Finset.range k,
          (φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false)) ^ 2 := by
      rw [Finset.sum_image (fun a _ c _ h ↦ hf1 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw : b (z + (i : ℤ), false) (z + ((i : ℤ) + 1), false) = 1 / 4 := by
        dsimp only [b]; rw [show z + ((i : ℤ) + 1) = (z + (i : ℤ)) + 1 by ring,
          intBoolWeight_spine_right]
      dsimp only [f1]; rw [hw]
    have hsum2 : ∑ p ∈ E2, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        (1 / 4) * ∑ i ∈ Finset.range k,
          (φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false)) ^ 2 := by
      rw [Finset.sum_image (fun a _ c _ h ↦ hf2 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw : b (z + ((i : ℤ) + 1), false) (z + (i : ℤ), false) = 1 / 4 := by
        dsimp only [b]; rw [show (z + (i : ℤ)) = (z + ((i : ℤ) + 1)) - 1 by ring,
          intBoolWeight_spine_left]
      dsimp only [f2]; rw [hw]; ring
    rw [Finset.sum_union hdisj, hsum1, hsum2, ← htsum_eq] at hE_le
    have hsteps : ∑ i ∈ Finset.range k,
          (φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false)) ^ 2 ≤
        4 * schrodingerForm b 0 φ := by linarith only [hE_le]
    have hk_le : (k : ℝ) ≤ (S.card : ℝ) :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk_range))).trans hP_le
    calc (φ (z, false)) ^ 2
        ≤ (k : ℝ) * ∑ i ∈ Finset.range k,
            (φ (z + (i : ℤ), false) - φ (z + ((i : ℤ) + 1), false)) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * (4 * schrodingerForm b 0 φ) :=
          mul_le_mul hk_le hsteps (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hN_pos.le
      _ = 4 * (S.card : ℝ) * schrodingerForm b 0 φ := by ring
  have hform0 : 0 ≤ schrodingerForm b 0 φ := schrodingerForm_zero_pot_nonneg hb φ
  have hsum_spine : ∑ z ∈ P, (φ (z, false)) ^ 2 ≤
      4 * (S.card : ℝ) ^ 2 * schrodingerForm b 0 φ := by
    calc ∑ z ∈ P, (φ (z, false)) ^ 2
        ≤ ∑ _z ∈ P, (4 * (S.card : ℝ) * schrodingerForm b 0 φ) := Finset.sum_le_sum hpt_spine
      _ = (P.card : ℝ) * (4 * (S.card : ℝ) * schrodingerForm b 0 φ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (4 * (S.card : ℝ) * schrodingerForm b 0 φ) :=
          mul_le_mul_of_nonneg_right hP_le (mul_nonneg (mul_nonneg zero_le_four hN_pos.le) hform0)
      _ = 4 * (S.card : ℝ) ^ 2 * schrodingerForm b 0 φ := by ring
  have hpendant : ∑ z ∈ P, (φ (z, true) - φ (z, false)) ^ 2 ≤ 2 * schrodingerForm b 0 φ := by
    let g1 : ℤ → (ℤ × Bool) × (ℤ × Bool) := fun j ↦ ((j, false), (j, true))
    let g2 : ℤ → (ℤ × Bool) × (ℤ × Bool) := fun j ↦ ((j, true), (j, false))
    have hg1 : Function.Injective g1 := fun a c h ↦
      congrArg (fun p : (ℤ × Bool) × (ℤ × Bool) ↦ p.1.1) h
    have hg2 : Function.Injective g2 := fun a c h ↦
      congrArg (fun p : (ℤ × Bool) × (ℤ × Bool) ↦ p.1.1) h
    let Ep1 := P.image g1
    let Ep2 := P.image g2
    have hdisj : Disjoint Ep1 Ep2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, hc⟩ := Finset.mem_image.mp hp2
      have hsub := congrArg (fun q : (ℤ × Bool) × (ℤ × Bool) ↦ q.1.2) hc
      simp [g1, g2] at hsub
    have hEp_le := hsum_bd.sum_le_tsum (Ep1 ∪ Ep2) fun p _ ↦
      mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    have hs1 : ∑ p ∈ Ep1, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        ∑ j ∈ P, W j * (φ (j, true) - φ (j, false)) ^ 2 := by
      rw [Finset.sum_image (fun a _ c _ h ↦ hg1 h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : b (j, false) (j, true) = W j := intBoolWeight_pendant_ft W j
      dsimp only [g1]; rw [hw]; ring
    have hs2 : ∑ p ∈ Ep2, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        ∑ j ∈ P, W j * (φ (j, true) - φ (j, false)) ^ 2 := by
      rw [Finset.sum_image (fun a _ c _ h ↦ hg2 h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : b (j, true) (j, false) = W j := intBoolWeight_pendant_tf W j
      dsimp only [g2]; rw [hw]
    rw [Finset.sum_union hdisj, hs1, hs2, ← htsum_eq] at hEp_le
    have hlow : ∑ j ∈ P, (φ (j, true) - φ (j, false)) ^ 2 ≤
        ∑ j ∈ P, 2 * W j * (φ (j, true) - φ (j, false)) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by nlinarith [hW j, sq_nonneg (φ (j, true) - φ (j, false))]
    have heq : ∑ j ∈ P, 2 * W j * (φ (j, true) - φ (j, false)) ^ 2 =
        2 * ∑ j ∈ P, W j * (φ (j, true) - φ (j, false)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith only [hlow, heq, hEp_le]
  have hS_sub : S ⊆ P ×ˢ (Finset.univ : Finset Bool) := fun x hx ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
  have hnorm_eq : weightedNormSq (fun _ ↦ (1 : ℝ)) φ = ∑ x ∈ S, (φ x) ^ 2 := by
    rw [weightedNormSq_eq_sum_of_support_subset hφ_supp]
    exact Finset.sum_congr rfl fun _ _ ↦ one_mul _
  have hsum_sq_le : ∑ x ∈ S, (φ x) ^ 2 ≤
      ∑ j ∈ P, (3 * (φ (j, false)) ^ 2 + 2 * (φ (j, true) - φ (j, false)) ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _).trans ?_
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    linarith only [sq_nonneg (φ (j, true) - 2 * φ (j, false))]
  have hsum_sq : ∑ x ∈ S, (φ x) ^ 2 ≤ 16 * (S.card : ℝ) ^ 2 * schrodingerForm b 0 φ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_sq_le
    have hN2 : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 := one_le_pow₀ hN_ge_1
    have h4 : 2 * (2 * schrodingerForm b 0 φ) ≤ 4 * (S.card : ℝ) ^ 2 * schrodingerForm b 0 φ := by
      nlinarith only [hN2, hform0]
    linarith only [hsum_sq_le, hsum_spine, hpendant, h4]
  rw [hnorm_eq]
  have hmul : (1 / (16 * (S.card : ℝ) ^ 2)) * ∑ x ∈ S, (φ x) ^ 2 ≤
      (1 / (16 * (S.card : ℝ) ^ 2)) * (16 * (S.card : ℝ) ^ 2 * schrodingerForm b 0 φ) :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  refine hmul.trans_eq ?_
  have h16N : (16 : ℝ) * (S.card : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [h16N]

/-- Global relative Faber-Krahn inequality $FK(1, 1 / 576, 1)$ everywhere on `ℤ × Bool` for
`intBoolWeight W` and counting measure $m \equiv 1$ whenever $W \ge 1 / 2$. -/
theorem faberKrahnFrom_intBool_counting {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    FaberKrahnFrom (intBoolWeight W) (fun _ ↦ 1) (intBoolDist W hW) 1 (fun _ _ ↦ 1 / 576)
      (fun _ _ ↦ 1) Set.univ := by
  have hG := isIntrinsicPathMetric_intBool hW
  intro x _ r hr U hU hUsub
  have hU_fin : U.Finite := (hG.hballs x r).subset hUsub
  have hmU_pos : 0 < subsetMeasure (fun _ ↦ 1) U :=
    subsetMeasure_pos_of_nonempty_finite hG.hm hU hU_fin
  have hmB_le : subsetMeasure (fun _ ↦ 1) (intrinsicBall (intBoolDist W hW) x r) ≤ 6 * r :=
    subsetMeasure_intBoolDist_ball_counting_le hW x hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlhs : ((1 / 576 : ℝ) / r ^ 2) *
      (subsetMeasure (fun _ ↦ 1) (intrinsicBall (intBoolDist W hW) x r) /
        subsetMeasure (fun _ ↦ 1) U) ^ (2 / (1 : ℝ)) ≤
      1 / (16 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) := by
    rw [div_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq : (subsetMeasure (fun _ ↦ 1) (intrinsicBall (intBoolDist W hW) x r) /
          subsetMeasure (fun _ ↦ 1) U) ^ 2 ≤
        (6 * r / subsetMeasure (fun _ ↦ 1) U) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (subsetMeasure_nonneg hG.hm.nonneg _) hmU_pos.le)
        (div_le_div_of_nonneg_right hmB_le hmU_pos.le) 2
    calc ((1 / 576 : ℝ) / r ^ 2) *
          (subsetMeasure (fun _ ↦ 1) (intrinsicBall (intBoolDist W hW) x r) /
            subsetMeasure (fun _ ↦ 1) U) ^ 2
        ≤ ((1 / 576 : ℝ) / r ^ 2) * (6 * r / subsetMeasure (fun _ ↦ 1) U) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (16 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) := by
          field_simp [hr_pos.ne', hmU_pos.ne']; ring
  exact hlhs.trans (dirichletEigenvalue_intBool_ge_of_finite hW hU hU_fin)

private lemma faberKrahnFrom_intBool_mono_R {X : Type*} {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} {R₁ R₂ : ℝ} {a n : X → ℝ → ℝ} {B : Set X} (hR : R₁ ≤ R₂)
    (hFK : FaberKrahnFrom b m ρ R₁ a n B) : FaberKrahnFrom b m ρ R₂ a n B :=
  fun x hx r hr U hU hUsub ↦ hFK x hx r (hR.trans hr) U hU hUsub

/-- Simultaneous forward `(G), (L), (V)` and unconditional counting + general converse
`FaberKrahnFrom` on `(ℤ × Bool, intBoolWeight W, 1)` for every leaf weight $W \ge 1 / 2$. -/
theorem intBool_counting_and_general_characterization {W : ℤ → ℝ} (hW : ∀ k, 1 / 2 ≤ W k) :
    let b := intBoolWeight W
    let m : ℤ × Bool → ℝ := fun _ ↦ 1
    let ρ := intBoolDist W hW
    let C_cnt := countingFwdConst 1 (1 / 576) 1
    let C_gen := generalFwdConst 1 288 (fun _ _ ↦ 1 / 576) (fun _ _ ↦ 1)
    let A_cnt := countingConvScaleA b ρ 289 C_cnt 1
    let A_gen := generalConvScaleA b m ρ 288 C_gen (fun _ _ ↦ 1)
    IsIntrinsicPathMetric b m ρ ∧
      jumpSize b ρ = 1 ∧
      intrinsicDiam ρ = ⊤ ∧
      (1 ≤ C_cnt ∧
        GaussianUpperBoundFrom b m ρ 289
          (fun x y s ↦ C_cnt * psiTerm b m ρ 1 (fun _ _ ↦ 1) x y s) (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ 289
          (fun x _ ↦ C_cnt * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ C_cnt * phiFull b m 1 289 (fun _ _ ↦ 1) x r R') (fun _ _ ↦ 1)
          Set.univ) ∧
      ((∀ x s, 1 ≤ C_gen x s) ∧
        GaussianUpperBoundFrom b m ρ 288
          (fun x y s ↦ max (C_gen x s) (C_gen y s) *
            psiTerm b m ρ 1 (fun _ _ ↦ 1) x y s) (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ 288
          (fun x s ↦ C_gen x s * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ C_gen x R' * phiFull b m 1 288 (fun _ _ ↦ 1) x r R') (fun _ _ ↦ 1)
          Set.univ) ∧
      FaberKrahnFrom b m ρ (8 * varScaleThreshold 289 4)
        (convVarConst ρ 289 A_cnt (fun _ _ ↦ C_cnt) (fun _ _ ↦ 1))
        (convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1)) Set.univ ∧
      FaberKrahnFrom b m ρ (8 * Real.exp (max 1 (8 * 288)))
        (convVarConst ρ 288 A_gen C_gen (fun _ _ ↦ 1))
        (convVarDim b m ρ 288 A_gen (fun _ _ ↦ 1)) Set.univ := by
  intro b m ρ C_cnt C_gen A_cnt A_gen
  have hG := isIntrinsicPathMetric_intBool hW
  have hS : jumpSize b ρ = 1 := jumpSize_intBool_eq_one hW
  have hdiam : intrinsicDiam ρ = ⊤ := intrinsicDiam_intBool_eq_top hW
  have hFK1 := faberKrahnFrom_intBool_counting hW
  have hcnt_fwd := faberKrahnFrom_implies_gaussian_regularity_doubling_counting hG (R := 289)
    (by rw [countingFwdThreshold_def, hS]; norm_num) (by norm_num : (0 : ℝ) < 1 / 576) one_pos
    (faberKrahnFrom_intBool_mono_R (by norm_num) hFK1)
  rw [hS] at hcnt_fwd
  obtain ⟨hCcnt_ge, hGB_cnt, hLR_cnt, hVD_cnt⟩ := hcnt_fwd
  have hgen_fwd := faberKrahnFrom_implies_gaussian_regularity_doubling_general hG (R := 288)
    (by rw [generalFwdThreshold_def, hS]; norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ ↦ one_pos) (faberKrahnFrom_intBool_mono_R (by norm_num) hFK1)
  rw [hS] at hgen_fwd
  obtain ⟨_, hCgen_ge, hGB_gen, hLR_gen, hVD_gen⟩ := hgen_fwd
  have hFK_cnt := gaussian_regularity_doubling_implies_faberKrahnFrom_counting hG hdiam
    (R := 289) (by rw [countingFwdThreshold_def, hS]; norm_num) (zero_lt_one.trans_le hCcnt_ge)
    one_pos (by rw [hS]; exact hGB_cnt) hLR_cnt (by rw [hS]; exact hVD_cnt)
  rw [show (1 + 3 : ℝ) = 4 by norm_num] at hFK_cnt
  let C_gen_max : ℝ := C_gen (0, false) 288
  have hCgen_le : ∀ x s, C_gen x s ≤ C_gen_max := fun x s ↦ by
    dsimp only [C_gen_max, C_gen]
    simp_rw [generalFwdConst_def, fullDoublingConst_def]
    have h288 : ¬((288 : ℝ) < 288) := lt_irrefl 288
    simp only [h288, ↓reduceIte]
    split_ifs with hs
    · exact max_le_max_left _ (max_le_max_left _ ((le_max_left _ _).trans (le_max_right _ _)))
    · exact le_rfl
  have hCgen_max_ge : 1 ≤ C_gen_max := hCgen_ge (0, false) 288
  have hCgen_bdd : ∀ x a c, 0 < a → a ≤ c →
      BddAbove ((fun s ↦ |C_gen x s|) '' Set.Icc a c) := fun x _ _ _ _ ↦
    ⟨C_gen_max, by
      rintro _ ⟨s, _, rfl⟩
      dsimp only
      rw [abs_of_pos (zero_lt_one.trans_le (hCgen_ge x s))]
      exact hCgen_le x s⟩
  have hscale : ∀ o : ℤ × Bool, ∀ r, 8 * Real.exp (max 1 (8 * 288)) ≤ r →
      ∃ A : ℝ, 1 ≤ A ∧ oneHopScaleCond b m ρ 288 C_gen (fun _ _ ↦ 1) o r A ∧
        oneHopGrowthCond m ρ 288 C_gen (fun _ _ ↦ 1) o r A := by
    intro o r hr
    have h8_le : 8 * (288 : ℝ) ≤ r := by
      have hexp : 288 ≤ Real.exp (max 1 (8 * 288)) :=
        ((by norm_num : (288 : ℝ) ≤ 8 * 288).trans (le_max_right 1 _)).trans
          (by linarith [Real.add_one_le_exp (max 1 (8 * (288 : ℝ)))])
      linarith only [hr, hexp]
    obtain ⟨hS1, hGr1⟩ := countingConvScaleA_spec_of_diam_eq_top hG hdiam (R := 288)
      (C := C_gen_max) (n := 1) (by norm_num) one_pos h8_le (by rw [hS]; linarith only [h8_le])
    let A := countingConvScaleA b ρ 288 C_gen_max 1 o r
    have hA_ge_2 : 2 ≤ A := two_le_countingConvScaleA b ρ 288 C_gen_max 1 o r
    have hA_ge_1 : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 2).trans hA_ge_2
    let Q_in := innerTimeCyl ρ o r (innerScale 288 (varDimExpP ρ (fun _ _ ↦ 1) o r) r / 8)
      (2 * A * r)
    have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 8 * 288).trans_le h8_le
    have hp : 1 ≤ varDimExpP ρ (fun _ _ ↦ 1) o r := one_le_varDimExpP ρ (fun _ _ ↦ 1) o r
    have hr'_le : innerScale 288 (varDimExpP ρ (fun _ _ ↦ 1) o r) r ≤ r :=
      (innerScale_and_iotaScale_bounds hr_pos h8_le hp).2.2.1
    have hQ_ne : ((o, 2 * A * r) : (ℤ × Bool) × ℝ) ∈ Q_in :=
      mem_innerTimeCyl.mpr ⟨by dsimp only [ρ]; rw [hG.isPseudometric.self o]; exact hr_pos.le,
        by nlinarith only [hr'_le, hr_pos, hA_ge_1], le_rfl⟩
    have hCQ_bdd : BddAbove ((fun q : (ℤ × Bool) × ℝ ↦ |C_gen q.1 q.2|) '' Q_in) :=
      ⟨C_gen_max, by
        rintro _ ⟨q, _, rfl⟩
        dsimp only
        rw [abs_of_pos (zero_lt_one.trans_le (hCgen_ge q.1 q.2))]
        exact hCgen_le q.1 q.2⟩
    have hCQ_ge_1 : 1 ≤ setSup (fun q : (ℤ × Bool) × ℝ ↦ C_gen q.1 q.2) Q_in :=
      (hCgen_ge o (2 * A * r)).trans ((le_abs_self _).trans (abs_le_setSup hCQ_bdd hQ_ne))
    have hCQ_le : setSup (fun q : (ℤ × Bool) × ℝ ↦ C_gen q.1 q.2) Q_in ≤ C_gen_max := by
      rw [setSup_def]; refine csSup_le ⟨|C_gen o (2 * A * r)|, (o, 2 * A * r), hQ_ne, rfl⟩ ?_
      rintro _ ⟨q, _, rfl⟩
      dsimp only
      rw [abs_of_pos (zero_lt_one.trans_le (hCgen_ge q.1 q.2))]
      exact hCgen_le q.1 q.2
    have hCmax_sup : setSup (fun _ : (ℤ × Bool) × ℝ ↦ max 1 C_gen_max) Q_in = C_gen_max := by
      rw [setSup_def]
      have heq : (fun _ : (ℤ × Bool) × ℝ ↦ |max 1 C_gen_max|) '' Q_in = {C_gen_max} := by
        ext z
        simp only [max_eq_right hCgen_max_ge, abs_of_pos (zero_lt_one.trans_le hCgen_max_ge),
          Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨(o, 2 * A * r), hQ_ne, hz.symm⟩⟩
      rw [heq, csSup_singleton]
    have hmax_CQ_le : max 1 (setSup (fun q : (ℤ × Bool) × ℝ ↦ C_gen q.1 q.2) Q_in) ≤ C_gen_max :=
      max_le hCgen_max_ge hCQ_le
    have hmax_CQ_pos : 0 < max 1 (setSup (fun q : (ℤ × Bool) × ℝ ↦ C_gen q.1 q.2) Q_in) :=
      zero_lt_one.trans_le (le_max_left 1 _)
    have hnorm_eq : normWeightedDegree b m = weightedDegree b :=
      funext fun x ↦ by dsimp only [m]; simp
    refine ⟨A, hA_ge_1, ?_, ?_⟩
    · rw [oneHopScaleCond_def] at hS1 ⊢
      rw [hCmax_sup, max_eq_right hCgen_max_ge, hnorm_eq] at hS1
      rw [hnorm_eq]
      refine le_trans (Real.exp_le_exp.mpr ?_) hS1
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact pow_le_pow_left₀ hmax_CQ_pos.le hmax_CQ_le 2
    · rw [oneHopGrowthCond_def] at hGr1 ⊢
      rw [hCmax_sup, max_eq_right hCgen_max_ge] at hGr1
      have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith only [hA_ge_2])
      have hcoef : 2 / (C_gen_max * Real.log A) ≤
          2 / (max 1 (setSup (fun q : (ℤ × Bool) × ℝ ↦ C_gen q.1 q.2) Q_in) * Real.log A) :=
        div_le_div_of_nonneg_left zero_le_two (mul_pos hmax_CQ_pos hlogA_pos)
          (mul_le_mul_of_nonneg_right hmax_CQ_le hlogA_pos.le)
      exact hGr1.trans (mul_le_mul_of_nonneg_right hcoef (subsetMeasure_nonneg hG.hm.nonneg _))
  have hFK_gen := gaussian_regularity_doubling_implies_faberKrahnFrom_general hG hdiam (R := 288)
    (by norm_num) (by rw [hS]; norm_num) (fun _ _ _ ↦ one_pos)
    (fun _ _ _ _ _ ↦ ⟨1, fun _ ⟨_, _, hz⟩ ↦ hz ▸ by norm_num⟩)
    (fun x s _ ↦ zero_lt_one.trans_le (hCgen_ge x s)) hCgen_bdd hscale
    (by rw [hS]; exact hGB_gen) hLR_gen (by rw [hS]; exact hVD_gen)
  exact ⟨hG, hS, hdiam, ⟨hCcnt_ge, hGB_cnt, hLR_cnt, hVD_cnt⟩,
    ⟨hCgen_ge, hGB_gen, hLR_gen, hVD_gen⟩, hFK_cnt, hFK_gen⟩

end PendantSpineGraph

end Papers.arxiv_2410_11715
