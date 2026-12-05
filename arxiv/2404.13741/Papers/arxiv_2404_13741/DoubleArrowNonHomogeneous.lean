module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Cardinality
public import Papers.arxiv_2404_13741.DoubleArrowStructure
public import Papers.arxiv_2404_13741.Metrization

import all Papers.arxiv_2404_13741.Defs

/-!
# Non-Homogeneity of $\mathcal{C}_m(\mathbb{A})$ (Section 4, Part 3 and Theorem 1.3)

This module formalizes lines 285–337 of Section 4 and Theorem 1.3 (`\label{main4}`, lines 120–122)
of Sebastián Barría, *Hyperspaces of the double arrow* (`arXiv:2404.13741v1`):

- **Non-$G_\delta$ property of the diagonal curve
  $\Gamma \subseteq \Delta_{2m}(\mathbb{A})/{\approx}$ and existence of two strictly monotone
  coordinates $j_0 \neq j_1$** (line 291):
  - The diagonal embedding $\gamma \colon \mathbb{A} \to \Delta_{2m}(\mathbb{A})/{\approx}$,
    $\gamma(x) = [\overline{x}]$ (`diagonalIntervalQuotient`), and its range
    $\Gamma = \{[\overline{x}] : x \in \mathbb{A}\}$ (`diagonalIntervalQuotientRange`).
  - From Corollary 5.3 (`metrizableSpace_of_isGδ_diagonal`) and non-metrizability of $\mathbb{A}$
    (`DoubleArrow.not_metrizableSpace`), neither $\Delta_{\mathbb{A}} \subseteq \mathbb{A}^2$, nor
    $\Gamma \subseteq \Delta_{2m}(\mathbb{A})/{\approx}$, nor $\gamma '' J$ for any basic clopen
    interval $J \subseteq \mathbb{A}$ is a $G_\delta$-set
    (`DoubleArrow.not_isGδ_diagonal`, `not_isGδ_diagonalIntervalQuotientRange`,
    `not_isGδ_image_diagonalIntervalQuotient_clopenInterval`).
  - Conversely, every closed subset of $\mathbb{A}$ is a $G_\delta$-set
    (`DoubleArrow.IsClosed.isGδ`), and any closed image in $\mathbb{A}^{2m}$ with at most one
    non-constant coordinate is a $G_\delta$-set (`DoubleArrow.isGδ_image_of_atMostOneNonconst`).
  - Iterating Proposition 4.5 (`DoubleArrow.exists_clopenInterval_const_or_strictMonoOn`) $2m$ times
    yields a basic clopen interval $J \subseteq \mathbb{A}$ and two distinct coordinates
    $j_0 \neq j_1 \in \mathrm{Fin}(2m)$ on which $\alpha_{j_0}$ and $\alpha_{j_1}$ are strictly
    monotone (`exists_two_strictMonoOn_coords_of_homeomorph`).
- **Claim 4.8** (lines 295–297): Outside a countable subset $C \subseteq \pi''(J)$,
  $\pi(\alpha_{j_k}(\langle a, 0 \rangle)) = \pi(\alpha_{j_k}(\langle a, 1 \rangle))$ for both
  $k \in \{0, 1\}$, so $\alpha_{j_k}(\langle a, 0 \rangle)$ and $\alpha_{j_k}(\langle a, 1 \rangle)$
  lie on opposite sheets over the same first coordinate
  (`DoubleArrow.countable_coord_lowerOfIoo_ne_coord_upperOfIoo`,
  `DoubleArrow.exists_countable_coord_eq_of_strictMonoOn_pair`).
- **Claim 4.9** (lines 307–318): For any cut coordinate $0 < r < 1$, the clopen sets
  $U(r) = \bigcup_{j < 2m} \pi_j^{-1}([\langle 0, 1 \rangle, \langle r, 0 \rangle])$ and
  $V(r) = \bigcap_{j < 2m} \pi_j^{-1}([\langle r, 1 \rangle, \langle 1, 0 \rangle])$ (and their
  order-duals) are saturated with respect to $\approx$, and their quotient images $\tilde{U}(r)$ and
  $\tilde{V}(r)$ form a clopen partition of $\Delta_{2m}(\mathbb{A})/{\approx}$
  (`preimage_mk_image_tupleSomeLeLower`, `preimage_mk_image_tupleAllGeUpper`,
  `isClopen_image_tupleSomeLeLower`, `isClopen_image_tupleAllGeUpper`).
- **Claim 4.10** (lines 321–328): For any infinite subset $B \subseteq \pi''(J) \setminus C$, the
  sets $\{P_a^* : a \in B\}$ and $\{P_a^- : a \in B\}$ have the same accumulation points in
  $\mathbb{A}^{2m}$ (`infinite_nhds_update_iff_infinite_nhds`,
  `accPt_image_update_iff_accPt_image`).
- **Theorem 1.3 (`\label{main4}`)** (lines 120–122 and 288–331): For every $m \ge 1$,
  $\Delta_{2m}(\mathbb{A})/{\approx}$ is not homeomorphic to $\mathbb{A}^{2m}$
  (`not_nonempty_intervalQuotient_homeomorph_pi`), and $\mathcal{C}_m(\mathbb{A})$ is not
  topologically homogeneous
  (`not_isTopologicallyHomogeneous_closedIntervalUnionHyperspace_doubleArrow`).
-/

public noncomputable section

namespace Papers.arxiv_2404_13741

open Cardinal Filter Function Set Topology TopologicalSpace

/-! ### 1. The Diagonal Curve $\Gamma \subseteq \Delta_{2m}(\mathbb{A})/{\approx}$ and
Non-$G_\delta$ Property -/

section DiagonalCurve

/-- The diagonal map $\gamma \colon \mathbb{A} \to \Delta_{2m}(\mathbb{A})/{\approx}$ sending
$x \in \mathbb{A}$ to the equivalence class $[\overline{x}]$ of the constant $2m$-tuple
$\overline{x}$ (Section 4, proof of Theorem 1.3, p. 6, line 291). -/
def diagonalIntervalQuotient (m : ℕ) (x : DoubleArrow) :
    OrderedTupleIntervalQuotient DoubleArrow m :=
  OrderedTupleIntervalQuotient.mk (OrderedTuple.const (2 * m) x)

lemma diagonalIntervalQuotient_def (m : ℕ) (x : DoubleArrow) :
    diagonalIntervalQuotient m x =
      OrderedTupleIntervalQuotient.mk (OrderedTuple.const (2 * m) x) := by
  rfl

@[continuity, fun_prop]
theorem continuous_diagonalIntervalQuotient (m : ℕ) :
    Continuous (diagonalIntervalQuotient m) := by
  refine OrderedTupleIntervalQuotient.continuous_mk.comp ?_
  exact Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_id) _

theorem injective_diagonalIntervalQuotient {m : ℕ} (hm : 1 ≤ m) :
    Injective (diagonalIntervalQuotient m) := by
  intro x y hxy
  have h1 : (OrderedTuple.const (2 * m) x).intervalUnion =
      (OrderedTuple.const (2 * m) y).intervalUnion :=
    OrderedTupleIntervalQuotient.mk_eq_mk_iff.mp hxy
  rw [OrderedTuple.intervalUnion_const hm, OrderedTuple.intervalUnion_const hm] at h1
  exact Set.singleton_injective h1

/-- The diagonal subset $\Gamma = \{[\overline{x}] \in \Delta_{2m}(\mathbb{A})/{\approx} :
x \in \mathbb{A}\}$ (Section 4, proof of Theorem 1.3, p. 6, line 291). -/
def diagonalIntervalQuotientRange (m : ℕ) :
    Set (OrderedTupleIntervalQuotient DoubleArrow m) :=
  Set.range (diagonalIntervalQuotient m)

lemma diagonalIntervalQuotientRange_def (m : ℕ) :
    diagonalIntervalQuotientRange m = Set.range (diagonalIntervalQuotient m) := by
  rfl

/-- Auxiliary continuous map $\psi \colon \mathbb{A} \times \mathbb{A} \to \Delta_{2m}(\mathbb{A})$
sending $(x, y)$ to the non-decreasing $2m$-tuple $(\min(x, y), \max(x, y), \dots, \max(x, y))$
whose interval union is $[\min(x, y), \max(x, y)]$. -/
private def pairToOrderedTuple (m : ℕ) (p : DoubleArrow × DoubleArrow) :
    OrderedTuple DoubleArrow (2 * m) :=
  ⟨fun k ↦ if k.1 = 0 then min p.1 p.2 else max p.1 p.2, fun i j hij ↦ by
    change i.1 ≤ j.1 at hij
    dsimp
    split_ifs with hi hj hj
    · exact le_rfl
    · exact min_le_max
    · omega
    · exact le_rfl⟩

private lemma continuous_pairToOrderedTuple (m : ℕ) :
    Continuous (pairToOrderedTuple m) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceIte]
    exact continuous_min
  · simp only [hk, ↓reduceIte]
    exact continuous_max

private lemma intervalUnion_pairToOrderedTuple {m : ℕ} (hm : 1 ≤ m)
    (p : DoubleArrow × DoubleArrow) :
    (pairToOrderedTuple m p).intervalUnion = Set.Icc (min p.1 p.2) (max p.1 p.2) := by
  ext z
  simp only [OrderedTuple.intervalUnion_def, mem_iUnion, mem_Icc, pairToOrderedTuple]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hmin : min p.1 p.2 ≤ (if (finTwoMul i).1 = 0 then min p.1 p.2 else max p.1 p.2) := by
      split_ifs <;> [exact le_rfl; exact min_le_max]
    have hmax :
        (if (finTwoMulAddOne i).1 = 0 then min p.1 p.2 else max p.1 p.2) ≤ max p.1 p.2 := by
      split_ifs <;> [exact min_le_max; exact le_rfl]
    exact ⟨hmin.trans h1, h2.trans hmax⟩
  · rintro ⟨h1, h2⟩
    let i₀ : Fin m := ⟨0, hm⟩
    have h0 : (finTwoMul i₀).1 = 0 := rfl
    have h1' : (finTwoMulAddOne i₀).1 ≠ 0 := by
      change 2 * 0 + 1 ≠ 0
      omega
    exact ⟨i₀, by simpa [h0] using h1, by simpa [h1'] using h2⟩

private lemma mk_pairToOrderedTuple_mem_image_diagonalIntervalQuotient_iff
    {m : ℕ} (hm : 1 ≤ m) {S : Set DoubleArrow} {x y : DoubleArrow} :
    OrderedTupleIntervalQuotient.mk (pairToOrderedTuple m (x, y)) ∈
      diagonalIntervalQuotient m '' S ↔ x = y ∧ x ∈ S := by
  simp only [mem_image, diagonalIntervalQuotient_def, OrderedTupleIntervalQuotient.mk_eq_mk_iff,
    OrderedTuple.intervalUnion_const hm, intervalUnion_pairToOrderedTuple hm]
  constructor
  · rintro ⟨z, hzS, hIcc⟩
    have hmin : min x y ∈ ({z} : Set DoubleArrow) :=
      hIcc.symm ▸ ⟨le_rfl, min_le_max⟩
    have hmax : max x y ∈ ({z} : Set DoubleArrow) :=
      hIcc.symm ▸ ⟨min_le_max, le_rfl⟩
    rw [mem_singleton_iff] at hmin hmax
    have hle : max x y ≤ min x y := by rw [hmin, hmax]
    have hx : x = z := le_antisymm ((le_max_left x y).trans ( hmax.le))
      (hmin.symm.le.trans (min_le_left x y))
    have hy : y = z := le_antisymm ((le_max_right x y).trans (hmax.le))
      (hmin.symm.le.trans (min_le_right x y))
    exact ⟨hx.trans hy.symm, hx.symm ▸ hzS⟩
  · rintro ⟨rfl, hxS⟩
    refine ⟨x, hxS, ?_⟩
    simp

/-- The diagonal $\Delta_{\mathbb{A}} = \{(x, x) : x \in \mathbb{A}\} \subseteq \mathbb{A}^2$ is not
a $G_\delta$-set (Section 4, proof of Theorem 1.3, p. 6, line 291, from Corollary 5.3 and
non-metrizability of $\mathbb{A}$). -/
theorem DoubleArrow.not_isGδ_diagonal : ¬ IsGδ (Set.diagonal DoubleArrow) :=
  fun hdiag ↦ DoubleArrow.not_metrizableSpace (metrizableSpace_of_isGδ_diagonal hdiag)

/-- For any basic clopen interval $J = [\langle u, 1 \rangle, \langle v, 0 \rangle] \subseteq
\mathbb{A}$ ($u < v$), the diagonal of $J$ is not a $G_\delta$-set in $J \times J$. -/
theorem DoubleArrow.not_isGδ_diagonal_clopenInterval
    (u v : Set.Icc (0 : ℝ) 1) (huv : (u : ℝ) < (v : ℝ)) :
    ¬ IsGδ (Set.diagonal ↥(DoubleArrow.clopenInterval u v huv)) := by
  intro hdiag
  let e := DoubleArrow.clopenIntervalHomeomorph u v huv
  have : CompactSpace ↥(DoubleArrow.clopenInterval u v huv) := e.symm.compactSpace
  have : MetrizableSpace ↥(DoubleArrow.clopenInterval u v huv) :=
    metrizableSpace_of_isGδ_diagonal hdiag
  exact DoubleArrow.not_metrizableSpace e.symm.isEmbedding.metrizableSpace

/-- For $m \ge 1$ and any basic clopen interval
$J = [\langle u, 1 \rangle, \langle v, 0 \rangle] \subseteq \mathbb{A}$ ($u < v$), the image
$\gamma '' J = \{[\overline{x}] : x \in J\}$ is not a $G_\delta$-set in
$\Delta_{2m}(\mathbb{A})/{\approx}$. -/
theorem not_isGδ_image_diagonalIntervalQuotient_clopenInterval {m : ℕ} (hm : 1 ≤ m)
    (u v : Set.Icc (0 : ℝ) 1) (huv : (u : ℝ) < (v : ℝ)) :
    ¬ IsGδ (diagonalIntervalQuotient m '' DoubleArrow.clopenInterval u v huv) := by
  intro hG
  set J := DoubleArrow.clopenInterval u v huv
  let φ : ↥J × ↥J → OrderedTupleIntervalQuotient DoubleArrow m :=
    fun q ↦ OrderedTupleIntervalQuotient.mk (pairToOrderedTuple m (q.1.1, q.2.1))
  have hφ_cont : Continuous φ :=
    OrderedTupleIntervalQuotient.continuous_mk.comp
      ((continuous_pairToOrderedTuple m).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
  have hpre : φ ⁻¹' (diagonalIntervalQuotient m '' J) = Set.diagonal ↥J := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    simp only [mem_preimage, φ,
      mk_pairToOrderedTuple_mem_image_diagonalIntervalQuotient_iff hm,
      mem_diagonal_iff, Subtype.mk.injEq]
    exact ⟨And.left, fun h ↦ ⟨h, hx⟩⟩
  exact DoubleArrow.not_isGδ_diagonal_clopenInterval u v huv (hpre ▸ hG.preimage hφ_cont)

/-- For $m \ge 1$, the diagonal curve
$\Gamma = \{[\overline{x}] \in \Delta_{2m}(\mathbb{A})/{\approx} : x \in \mathbb{A}\}$ is not a
$G_\delta$-set in $\Delta_{2m}(\mathbb{A})/{\approx}$
(Section 4, proof of Theorem 1.3, p. 6, line 291). -/
theorem not_isGδ_diagonalIntervalQuotientRange {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGδ (diagonalIntervalQuotientRange m) := by
  have heq : diagonalIntervalQuotientRange m =
      diagonalIntervalQuotient m '' DoubleArrow.clopenInterval 0 1 zero_lt_one := by
    rw [DoubleArrow.clopenInterval_zero_one, image_univ, diagonalIntervalQuotientRange_def]
  rw [heq]
  exact not_isGδ_image_diagonalIntervalQuotient_clopenInterval hm 0 1 zero_lt_one

end DiagonalCurve

/-! ### 2. Closed Subsets of $\mathbb{A}$ Are $G_\delta$ and Existence of Two Strictly Monotone
Coordinates -/

namespace DoubleArrow

/-- Every closed subset $F \subseteq \mathbb{A}$ is a $G_\delta$-set ($\mathbb{A}$ is a
hereditarily Lindelöf compact Hausdorff space, hence perfectly normal; Section 4, proof of
Theorem 1.3, p. 6, line 291). -/
theorem IsClosed.isGδ {F : Set DoubleArrow} (hF : IsClosed F) : IsGδ F := by
  let Y : Set SplitInterval := Subtype.val '' Fᶜ
  have hFc_open : IsOpen Fᶜ := hF.isOpen_compl
  have hex : ∀ y : ↥Y, ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      y.1 ∈ Subtype.val '' clopenInterval a b hab ∧
      clopenInterval a b hab ⊆ Fᶜ := by
    rintro ⟨_, x, hxFc, rfl⟩
    obtain ⟨a, b, hab, hxI, hIFc⟩ := exists_clopenInterval_subset hFc_open hxFc
    exact ⟨a, b, hab, ⟨x, hxI, rfl⟩, hIFc⟩
  choose a b hab hy_mem hI_sub using hex
  let I : ↥Y → Set DoubleArrow := fun y ↦ clopenInterval (a y) (b y) (hab y)
  let W : ↥Y → Set SplitInterval := fun y ↦ Subtype.val '' I y
  have hW_open : ∀ y : ↥Y, IsOpen (W y) := fun y ↦
    isClopen_Icc_doubleArrow.isOpen.isOpenMap_subtype_val (I y)
      (isOpen_clopenInterval (a y) (b y) (hab y))
  let U : ↥Y → Set ↥Y := fun y ↦ Subtype.val ⁻¹' W y
  have hcov : Set.IsOpenCover (Set.range U) := by
    refine ⟨?_, eq_univ_of_forall fun y ↦ mem_sUnion.mpr ⟨U y, mem_range_self y, hy_mem y⟩⟩
    rintro _ ⟨y, rfl⟩
    exact (hW_open y).preimage continuous_subtype_val
  have hlin : lindelofDegree ↥Y ≤ Cardinal.aleph0 :=
    (le_csSup (bddAbove_hereditaryLindelofDegree_range SplitInterval) ⟨Y, rfl⟩).trans_eq
      SplitInterval.hereditaryLindelofDegree_eq_aleph0
  obtain ⟨𝒱, h𝒱_sub, h𝒱_card, h𝒱_union⟩ := lindelofDegree_le_iff.mp hlin (Set.range U) hcov
  have h𝒱_cnt : 𝒱.Countable := Cardinal.le_aleph0_iff_set_countable.mp h𝒱_card
  have : Countable ↥𝒱 := h𝒱_cnt.to_subtype
  choose idx hidx using fun V : ↥𝒱 ↦ h𝒱_sub V.2
  have hFc_eq : Fᶜ = ⋃ V : ↥𝒱, I (idx V) := by
    refine Subset.antisymm (fun x hxFc ↦ ?_) (iUnion_subset fun V ↦ hI_sub (idx V))
    let y : ↥Y := ⟨x.1, ⟨x, hxFc, rfl⟩⟩
    have hy : y ∈ ⋃₀ 𝒱 := h𝒱_union.symm ▸ mem_univ y
    obtain ⟨V, hV𝒱, hyV⟩ := mem_sUnion.mp hy
    have hyU : y ∈ U (idx ⟨V, hV𝒱⟩) := by
      rw [hidx ⟨V, hV𝒱⟩]
      exact hyV
    obtain ⟨z, hzI, hzx⟩ := hyU
    exact mem_iUnion.mpr ⟨⟨V, hV𝒱⟩, Subtype.val_injective hzx ▸ hzI⟩
  have hF_eq : F = ⋂ V : ↥𝒱, (I (idx V))ᶜ := by
    rw [← compl_compl F, hFc_eq, compl_iUnion]
  rw [hF_eq]
  exact IsGδ.iInter_of_isOpen fun V ↦
    (isClosed_clopenInterval (a (idx V)) (b (idx V)) (hab (idx V))).isOpen_compl

/-- In $\mathbb{A}^n$, the image $\alpha '' J$ of any nonempty closed subset
$J \subseteq \mathbb{A}$ under a continuous map $\alpha \colon \mathbb{A} \to \mathbb{A}^n$ that is
constant on $J$ in all coordinates except at most one coordinate $j_0$ is a $G_\delta$-set in
$\mathbb{A}^n$ (Section 4, proof of Theorem 1.3, p. 6, line 291). -/
theorem isGδ_image_of_atMostOneNonconst {n : ℕ} {α : DoubleArrow → Fin n → DoubleArrow}
    (hα : Continuous α) {J : Set DoubleArrow} (hJ_closed : IsClosed J) (hJ_ne : J.Nonempty)
    (j₀ : Fin n) (hconst : ∀ j : Fin n, j ≠ j₀ → ∀ x ∈ J, ∀ y ∈ J, α x j = α y j) :
    IsGδ (α '' J) := by
  obtain ⟨x₀, hx₀J⟩ := hJ_ne
  have himg_eq : α '' J = ⋂ j : Fin n, (fun w : Fin n → DoubleArrow ↦ w j) ⁻¹'
      ((fun x : DoubleArrow ↦ α x j) '' J) := by
    ext w
    simp only [mem_image, mem_iInter, mem_preimage]
    refine ⟨fun ⟨x, hxJ, hwx⟩ j ↦ ⟨x, hxJ, by rw [hwx]⟩, fun hw ↦ ?_⟩
    obtain ⟨x, hxJ, hxj₀⟩ := hw j₀
    refine ⟨x, hxJ, funext fun j ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj
      exact hxj₀
    · obtain ⟨y, hyJ, hyj⟩ := hw j
      exact (hconst j hj x hxJ y hyJ).trans hyj
  rw [himg_eq]
  refine IsGδ.iInter fun j ↦ ?_
  have hcont_j : Continuous (fun x : DoubleArrow ↦ α x j) :=
    (continuous_apply j).comp hα
  have hclosed_j : IsClosed ((fun x : DoubleArrow ↦ α x j) '' J) :=
    (hJ_closed.isCompact.image hcont_j).isClosed
  exact (IsClosed.isGδ hclosed_j).preimage (continuous_apply j)

/-- Iterating **Proposition 4.5 (`\label{basiclema}`)** $k$ times produces a basic clopen
subinterval $J = [\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq
[\langle u, 1 \rangle, \langle v, 0 \rangle]$ on which each of $k$ continuous functions
$f_j \colon \mathbb{A} \to \mathbb{A}$ is either constant, strictly increasing, or strictly
decreasing (Section 4, proof of Theorem 1.3, p. 6, line 291). -/
theorem exists_clopenInterval_forall_const_or_strictMonoOn :
    ∀ {k : ℕ} {f : Fin k → DoubleArrow → DoubleArrow},
      (∀ j : Fin k, Continuous (f j)) →
      ∀ {u v : Set.Icc (0 : ℝ) 1} (_ : (u : ℝ) < (v : ℝ)),
        ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
          u ≤ a ∧ b ≤ v ∧
          ∀ j : Fin k,
            (∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, f j x = f j y) ∨
            StrictMonoOn (f j) (clopenInterval a b hab) ∨
            StrictAntiOn (f j) (clopenInterval a b hab)
  | 0, _, _, u, v, huv => ⟨u, v, huv, le_rfl, le_rfl, fun j ↦ Fin.elim0 j⟩
  | k + 1, f, hf, u, v, huv => by
    obtain ⟨a₁, b₁, hab₁, hua₁, hb₁v, hinit⟩ :=
      exists_clopenInterval_forall_const_or_strictMonoOn
        (f := fun j : Fin k ↦ f j.castSucc) (fun j ↦ hf j.castSucc) huv
    obtain ⟨a, b, hab, ha₁a, hbb₁, hlast⟩ :=
      exists_clopenInterval_const_or_strictMonoOn (hf (Fin.last k)) hab₁
    have hsub : clopenInterval a b hab ⊆ clopenInterval a₁ b₁ hab₁ :=
      clopenInterval_subset_clopenInterval hab₁ hab ha₁a hbb₁
    refine ⟨a, b, hab, hua₁.trans ha₁a, hbb₁.trans hb₁v, Fin.lastCases hlast fun j ↦ ?_⟩
    rcases hinit j with hconst | hmono | hanti
    · exact Or.inl fun x hx y hy ↦ hconst x (hsub hx) y (hsub hy)
    · exact Or.inr (Or.inl (hmono.mono hsub))
    · exact Or.inr (Or.inr (hanti.mono hsub))

end DoubleArrow

/-- Given a homeomorphism $h \colon \Delta_{2m}(\mathbb{A})/{\approx} \simeq_t \mathbb{A}^{2m}$ with
$m \ge 1$ and $\alpha(x) = h([\overline{x}])$, there exist a basic clopen interval
$J = [\langle u, 1 \rangle, \langle v, 0 \rangle] \subseteq \mathbb{A}$ ($u < v$) and two distinct
coordinates $j_0 \neq j_1 \in \mathrm{Fin}(2m)$ such that $\alpha_{j_0}$ and $\alpha_{j_1}$ are both
strictly monotone on $J$ (Section 4, proof of Theorem 1.3, p. 6, line 291). -/
theorem exists_two_strictMonoOn_coords_of_homeomorph {m : ℕ} (hm : 1 ≤ m)
    (h : OrderedTupleIntervalQuotient DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow)) :
    ∃ (u v : Set.Icc (0 : ℝ) 1) (huv : (u : ℝ) < (v : ℝ)) (j₀ j₁ : Fin (2 * m)),
      j₀ ≠ j₁ ∧
      (StrictMonoOn (fun x ↦ h (diagonalIntervalQuotient m x) j₀)
        (DoubleArrow.clopenInterval u v huv) ∨
       StrictAntiOn (fun x ↦ h (diagonalIntervalQuotient m x) j₀)
        (DoubleArrow.clopenInterval u v huv)) ∧
      (StrictMonoOn (fun x ↦ h (diagonalIntervalQuotient m x) j₁)
        (DoubleArrow.clopenInterval u v huv) ∨
       StrictAntiOn (fun x ↦ h (diagonalIntervalQuotient m x) j₁)
        (DoubleArrow.clopenInterval u v huv)) := by
  let α : DoubleArrow → Fin (2 * m) → DoubleArrow :=
    fun x ↦ h (diagonalIntervalQuotient m x)
  have hα_cont : Continuous α :=
    h.continuous.comp (continuous_diagonalIntervalQuotient m)
  obtain ⟨u, v, huv, -, -, hcoords⟩ :=
    DoubleArrow.exists_clopenInterval_forall_const_or_strictMonoOn
      (f := fun j x ↦ α x j) (fun j ↦ (continuous_apply j).comp hα_cont)
      (u := 0) (v := 1) zero_lt_one
  set J := DoubleArrow.clopenInterval u v huv
  let P : Fin (2 * m) → Prop :=
    fun j ↦ StrictMonoOn (fun x ↦ α x j) J ∨ StrictAntiOn (fun x ↦ α x j) J
  have hnot_all_const : ∀ j₀ : Fin (2 * m), ¬ (∀ j : Fin (2 * m), j ≠ j₀ →
      ∀ x ∈ J, ∀ y ∈ J, α x j = α y j) := by
    intro j₀ hconst
    have hG_α : IsGδ (α '' J) :=
      DoubleArrow.isGδ_image_of_atMostOneNonconst hα_cont
        (DoubleArrow.isClosed_clopenInterval u v huv)
        (DoubleArrow.clopenInterval_nonempty u v huv) j₀ hconst
    have hpre : h ⁻¹' (α '' J) = diagonalIntervalQuotient m '' J := by
      ext q
      simp [α, h.injective.eq_iff]
    exact not_isGδ_image_diagonalIntervalQuotient_clopenInterval hm u v huv
      (hpre ▸ hG_α.preimage h.continuous)
  have hex_first : ∃ j₀ : Fin (2 * m), P j₀ := by
    by_contra! hnone
    have h0 : Fin (2 * m) := ⟨0, by omega⟩
    refine hnot_all_const h0 fun j _ ↦ ?_
    rcases hcoords j with hconst | hstrict
    · exact hconst
    · exact (hnone j hstrict).elim
  obtain ⟨j₀, hj₀⟩ := hex_first
  have hex_second : ∃ j₁ : Fin (2 * m), j₁ ≠ j₀ ∧ P j₁ := by
    by_contra! hnone
    refine hnot_all_const j₀ fun j hj ↦ ?_
    rcases hcoords j with hconst | hstrict
    · exact hconst
    · exact (hnone j hj hstrict).elim
  obtain ⟨j₁, hj₁_ne, hj₁⟩ := hex_second
  exact ⟨u, v, huv, j₀, j₁, hj₁_ne.symm, hj₀, hj₁⟩

/-! ### 3. Claim 4.8: Immediate-Successor Property Outside a Countable Set -/

namespace DoubleArrow

/-- Coerce an element $t \in (u, v) \subseteq \mathbb{R}$ (with $u, v \in [0, 1]$) to
$[0, 1] \subseteq \mathbb{R}$. -/
def ofIooCoord {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) : Set.Icc (0 : ℝ) 1 :=
  ⟨t.1, u.2.1.trans t.2.1.le, t.2.2.le.trans v.2.2⟩

@[simp]
lemma coe_ofIooCoord {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (ofIooCoord t : ℝ) = (t : ℝ) := by
  rfl

/-- The lower-sheet point $\langle t, 0 \rangle \in \mathbb{A}_0$ for
$t \in (u, v) \subseteq (0, 1)$. -/
def lowerOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) : DoubleArrow :=
  lower (ofIooCoord t) (lt_of_le_of_lt u.2.1 t.2.1)

/-- The upper-sheet point $\langle t, 1 \rangle \in \mathbb{A}_1$ for
$t \in (u, v) \subseteq (0, 1)$. -/
def upperOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) : DoubleArrow :=
  upper (ofIooCoord t) (lt_of_lt_of_le t.2.2 v.2.2)

@[simp]
lemma coord_lowerOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (lowerOfIoo t).coord = ofIooCoord t := by
  rfl

@[simp]
lemma side_lowerOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (lowerOfIoo t).side = false := by
  rfl

@[simp]
lemma coord_upperOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (upperOfIoo t).coord = ofIooCoord t := by
  rfl

@[simp]
lemma side_upperOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (upperOfIoo t).side = true := by
  rfl

theorem lowerOfIoo_lt_upperOfIoo {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    lowerOfIoo t < upperOfIoo t :=
  lower_lt_upper (ofIooCoord t) (lt_of_le_of_lt u.2.1 t.2.1) (lt_of_lt_of_le t.2.2 v.2.2)

theorem upperOfIoo_lt_lowerOfIoo_of_lt {u v : Set.Icc (0 : ℝ) 1}
    {s t : Set.Ioo (u : ℝ) (v : ℝ)} (hst : s < t) :
    upperOfIoo s < lowerOfIoo t :=
  lt_iff.mpr (Or.inl hst)

theorem lowerOfIoo_mem_clopenInterval {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    lowerOfIoo t ∈ clopenInterval u v huv :=
  mem_clopenInterval_of_coord_mem_Ioo huv t.2.1 t.2.2

theorem upperOfIoo_mem_clopenInterval {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    upperOfIoo t ∈ clopenInterval u v huv :=
  mem_clopenInterval_of_coord_mem_Ioo huv t.2.1 t.2.2

private lemma countable_coord_lowerOfIoo_ne_coord_upperOfIoo_of_strictMonoOn
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {g : DoubleArrow → DoubleArrow} (hmono : StrictMonoOn g (clopenInterval u v huv)) :
    {t : Set.Ioo (u : ℝ) (v : ℝ) |
      (g (lowerOfIoo t)).coord ≠ (g (upperOfIoo t)).coord}.Countable := by
  set E := {t : Set.Ioo (u : ℝ) (v : ℝ) |
    (g (lowerOfIoo t)).coord ≠ (g (upperOfIoo t)).coord}
  have hlt : ∀ t : ↥E,
      ((g (lowerOfIoo t.1)).coord : ℝ) < ((g (upperOfIoo t.1)).coord : ℝ) := by
    intro t
    have h1 : g (lowerOfIoo t.1) < g (upperOfIoo t.1) :=
      hmono (lowerOfIoo_mem_clopenInterval huv t.1)
        (upperOfIoo_mem_clopenInterval huv t.1) (lowerOfIoo_lt_upperOfIoo t.1)
    exact lt_of_le_of_ne (coord_le_of_le h1.le) (Subtype.coe_ne_coe.mpr t.2)
  choose q hq₁ hq₂ using fun t : ↥E ↦ exists_rat_btwn (hlt t)
  have hq_inj : Injective q := by
    intro t₁ t₂ hqt
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with h12 | h21
    · have hmid : ((g (upperOfIoo t₁.1)).coord : ℝ) ≤ ((g (lowerOfIoo t₂.1)).coord : ℝ) :=
        coord_le_of_le (hmono (upperOfIoo_mem_clopenInterval huv t₁.1)
          (lowerOfIoo_mem_clopenInterval huv t₂.1)
          (upperOfIoo_lt_lowerOfIoo_of_lt h12)).le
      have hlt_q : (q t₁ : ℝ) < (q t₂ : ℝ) := (hq₂ t₁).trans_le (hmid.trans_lt (hq₁ t₂)).le
      exact lt_irrefl (q t₁ : ℝ) (hqt ▸ hlt_q)
    · have hmid : ((g (upperOfIoo t₂.1)).coord : ℝ) ≤ ((g (lowerOfIoo t₁.1)).coord : ℝ) :=
        coord_le_of_le (hmono (upperOfIoo_mem_clopenInterval huv t₂.1)
          (lowerOfIoo_mem_clopenInterval huv t₁.1)
          (upperOfIoo_lt_lowerOfIoo_of_lt h21)).le
      have hlt_q : (q t₂ : ℝ) < (q t₁ : ℝ) := (hq₂ t₂).trans_le (hmid.trans_lt (hq₁ t₁)).le
      exact lt_irrefl (q t₁ : ℝ) (hqt ▸ hlt_q)
  have : Countable ↥E := hq_inj.countable
  exact Set.countable_coe_iff.mp this

private lemma countable_coord_lowerOfIoo_ne_coord_upperOfIoo_of_strictAntiOn
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {g : DoubleArrow → DoubleArrow} (hanti : StrictAntiOn g (clopenInterval u v huv)) :
    {t : Set.Ioo (u : ℝ) (v : ℝ) |
      (g (lowerOfIoo t)).coord ≠ (g (upperOfIoo t)).coord}.Countable := by
  set E := {t : Set.Ioo (u : ℝ) (v : ℝ) |
    (g (lowerOfIoo t)).coord ≠ (g (upperOfIoo t)).coord}
  have hlt : ∀ t : ↥E,
      ((g (upperOfIoo t.1)).coord : ℝ) < ((g (lowerOfIoo t.1)).coord : ℝ) := by
    intro t
    have h1 : g (upperOfIoo t.1) < g (lowerOfIoo t.1) :=
      hanti (lowerOfIoo_mem_clopenInterval huv t.1)
        (upperOfIoo_mem_clopenInterval huv t.1) (lowerOfIoo_lt_upperOfIoo t.1)
    exact lt_of_le_of_ne (coord_le_of_le h1.le) (Subtype.coe_ne_coe.mpr t.2.symm)
  choose q hq₁ hq₂ using fun t : ↥E ↦ exists_rat_btwn (hlt t)
  have hq_inj : Injective q := by
    intro t₁ t₂ hqt
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with h12 | h21
    · have hmid : ((g (lowerOfIoo t₂.1)).coord : ℝ) ≤ ((g (upperOfIoo t₁.1)).coord : ℝ) :=
        coord_le_of_le (hanti (upperOfIoo_mem_clopenInterval huv t₁.1)
          (lowerOfIoo_mem_clopenInterval huv t₂.1)
          (upperOfIoo_lt_lowerOfIoo_of_lt h12)).le
      have hlt_q : (q t₂ : ℝ) < (q t₁ : ℝ) := (hq₂ t₂).trans_le (hmid.trans_lt (hq₁ t₁)).le
      exact lt_irrefl (q t₁ : ℝ) (hqt ▸ hlt_q)
    · have hmid : ((g (lowerOfIoo t₁.1)).coord : ℝ) ≤ ((g (upperOfIoo t₂.1)).coord : ℝ) :=
        coord_le_of_le (hanti (upperOfIoo_mem_clopenInterval huv t₂.1)
          (lowerOfIoo_mem_clopenInterval huv t₁.1)
          (upperOfIoo_lt_lowerOfIoo_of_lt h21)).le
      have hlt_q : (q t₁ : ℝ) < (q t₂ : ℝ) := (hq₂ t₁).trans_le (hmid.trans_lt (hq₁ t₂)).le
      exact lt_irrefl (q t₁ : ℝ) (hqt ▸ hlt_q)
  have : Countable ↥E := hq_inj.countable
  exact Set.countable_coe_iff.mp this

/-- For any function $g \colon \mathbb{A} \to \mathbb{A}$ that is strictly monotone on a basic
clopen interval $J = [\langle u, 1 \rangle, \langle v, 0 \rangle]$, the set of
$t \in (u, v)$ where $\pi(g(\langle t, 0 \rangle)) \neq \pi(g(\langle t, 1 \rangle))$ is countable
(Section 4, Claim 4.8, p. 6, lines 293–297; cf. `[BM23, Claim 3.5]`). -/
theorem countable_coord_lowerOfIoo_ne_coord_upperOfIoo
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {g : DoubleArrow → DoubleArrow}
    (hstrict : StrictMonoOn g (clopenInterval u v huv) ∨
      StrictAntiOn g (clopenInterval u v huv)) :
    {t : Set.Ioo (u : ℝ) (v : ℝ) |
      (g (lowerOfIoo t)).coord ≠ (g (upperOfIoo t)).coord}.Countable :=
  hstrict.elim (countable_coord_lowerOfIoo_ne_coord_upperOfIoo_of_strictMonoOn huv)
    (countable_coord_lowerOfIoo_ne_coord_upperOfIoo_of_strictAntiOn huv)

/-- **Claim 4.8** (Section 4, p. 6, lines 295–297):
If $g_0, g_1 \colon \mathbb{A} \to \mathbb{A}$ are strictly monotone on a basic clopen interval
$J = [\langle u, 1 \rangle, \langle v, 0 \rangle]$, there exists a countable subset
$C \subseteq (u, v)$ such that for every $t \in (u, v) \setminus C$:
- $\pi(g_0(\langle t, 0 \rangle)) = \pi(g_0(\langle t, 1 \rangle))$ and
  $g_0(\langle t, 0 \rangle), g_0(\langle t, 1 \rangle)$ lie on opposite sheets of $\mathbb{A}$;
- $\pi(g_1(\langle t, 0 \rangle)) = \pi(g_1(\langle t, 1 \rangle))$ and
  $g_1(\langle t, 0 \rangle), g_1(\langle t, 1 \rangle)$ lie on opposite sheets of $\mathbb{A}$. -/
theorem exists_countable_coord_eq_of_strictMonoOn_pair
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {g₀ g₁ : DoubleArrow → DoubleArrow}
    (hg₀ : StrictMonoOn g₀ (clopenInterval u v huv) ∨
      StrictAntiOn g₀ (clopenInterval u v huv))
    (hg₁ : StrictMonoOn g₁ (clopenInterval u v huv) ∨
      StrictAntiOn g₁ (clopenInterval u v huv)) :
    ∃ C : Set (Set.Ioo (u : ℝ) (v : ℝ)),
      C.Countable ∧
      ∀ t : Set.Ioo (u : ℝ) (v : ℝ), t ∉ C →
        ((g₀ (lowerOfIoo t)).coord = (g₀ (upperOfIoo t)).coord ∧
         (g₀ (lowerOfIoo t)).side ≠ (g₀ (upperOfIoo t)).side) ∧
        ((g₁ (lowerOfIoo t)).coord = (g₁ (upperOfIoo t)).coord ∧
         (g₁ (lowerOfIoo t)).side ≠ (g₁ (upperOfIoo t)).side) := by
  let C₀ := {t : Set.Ioo (u : ℝ) (v : ℝ) |
    (g₀ (lowerOfIoo t)).coord ≠ (g₀ (upperOfIoo t)).coord}
  let C₁ := {t : Set.Ioo (u : ℝ) (v : ℝ) |
    (g₁ (lowerOfIoo t)).coord ≠ (g₁ (upperOfIoo t)).coord}
  refine ⟨C₀ ∪ C₁, (countable_coord_lowerOfIoo_ne_coord_upperOfIoo huv hg₀).union
    (countable_coord_lowerOfIoo_ne_coord_upperOfIoo huv hg₁), fun t ht ↦ ?_⟩
  rw [mem_union, not_or] at ht
  have hc₀ : (g₀ (lowerOfIoo t)).coord = (g₀ (upperOfIoo t)).coord := not_not.mp ht.1
  have hc₁ : (g₁ (lowerOfIoo t)).coord = (g₁ (upperOfIoo t)).coord := not_not.mp ht.2
  have hne₀ : g₀ (lowerOfIoo t) ≠ g₀ (upperOfIoo t) := by
    rcases hg₀ with hm | ha
    · exact (hm (lowerOfIoo_mem_clopenInterval huv t)
        (upperOfIoo_mem_clopenInterval huv t) (lowerOfIoo_lt_upperOfIoo t)).ne
    · exact (ha (lowerOfIoo_mem_clopenInterval huv t)
        (upperOfIoo_mem_clopenInterval huv t) (lowerOfIoo_lt_upperOfIoo t)).ne'
  have hne₁ : g₁ (lowerOfIoo t) ≠ g₁ (upperOfIoo t) := by
    rcases hg₁ with hm | ha
    · exact (hm (lowerOfIoo_mem_clopenInterval huv t)
        (upperOfIoo_mem_clopenInterval huv t) (lowerOfIoo_lt_upperOfIoo t)).ne
    · exact (ha (lowerOfIoo_mem_clopenInterval huv t)
        (upperOfIoo_mem_clopenInterval huv t) (lowerOfIoo_lt_upperOfIoo t)).ne'
  exact ⟨⟨hc₀, fun hs₀ ↦ hne₀ (ext hc₀ hs₀)⟩, ⟨hc₁, fun hs₁ ↦ hne₁ (ext hc₁ hs₁)⟩⟩

end DoubleArrow

/-! ### 4. Claim 4.9: Saturated Clopen Partitions of $\Delta_{2m}(\mathbb{A})$ and
$\Delta_{2m}(\mathbb{A})/{\approx}$ -/

section Claim4_9

/-- The clopen subset
$U(r) = \bigcup_{j < 2m} \pi_j^{-1}([\langle 0, 1 \rangle, \langle r, 0 \rangle]) =
\{y \in \Delta_{2m}(\mathbb{A}) : \exists j,\, y(j) \le \langle r, 0 \rangle\}$
for $0 < r < 1$ (Section 4, proof of Theorem 1.3, p. 6, line 307). -/
def tupleSomeLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₀ : (0 : ℝ) < (r : ℝ)) :
    Set (OrderedTuple DoubleArrow (2 * m)) :=
  {y | ∃ j : Fin (2 * m), y.1 j ≤ DoubleArrow.lower r hr₀}

/-- The clopen subset
$V(r) = \bigcap_{j < 2m} \pi_j^{-1}([\langle r, 1 \rangle, \langle 1, 0 \rangle]) =
\{y \in \Delta_{2m}(\mathbb{A}) : \forall j,\, \langle r, 1 \rangle \le y(j)\}$
for $0 < r < 1$ (Section 4, proof of Theorem 1.3, p. 6, line 307). -/
def tupleAllGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₁ : (r : ℝ) < 1) :
    Set (OrderedTuple DoubleArrow (2 * m)) :=
  {y | ∀ j : Fin (2 * m), DoubleArrow.upper r hr₁ ≤ y.1 j}

/-- Dual clopen subset
$U'(r) = \bigcup_{j < 2m} \pi_j^{-1}([\langle r, 1 \rangle, \langle 1, 0 \rangle]) =
\{y \in \Delta_{2m}(\mathbb{A}) : \exists j,\, \langle r, 1 \rangle \le y(j)\}$
for $0 < r < 1$. -/
def tupleSomeGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₁ : (r : ℝ) < 1) :
    Set (OrderedTuple DoubleArrow (2 * m)) :=
  {y | ∃ j : Fin (2 * m), DoubleArrow.upper r hr₁ ≤ y.1 j}

/-- Dual clopen subset
$V'(r) = \bigcap_{j < 2m} \pi_j^{-1}([\langle 0, 1 \rangle, \langle r, 0 \rangle]) =
\{y \in \Delta_{2m}(\mathbb{A}) : \forall j,\, y(j) \le \langle r, 0 \rangle\}$
for $0 < r < 1$. -/
def tupleAllLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₀ : (0 : ℝ) < (r : ℝ)) :
    Set (OrderedTuple DoubleArrow (2 * m)) :=
  {y | ∀ j : Fin (2 * m), y.1 j ≤ DoubleArrow.lower r hr₀}

private lemma le_lower_iff_not_upper_le (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) (hr₁ : (r : ℝ) < 1) (p : DoubleArrow) :
    p ≤ DoubleArrow.lower r hr₀ ↔ ¬ (DoubleArrow.upper r hr₁ ≤ p) := by
  change p ∈ Set.Iic (DoubleArrow.lower r hr₀) ↔ ¬ (DoubleArrow.upper r hr₁ ≤ p)
  rw [DoubleArrow.Iic_lower_eq_Iio_upper r hr₀ hr₁, mem_Iio, not_le]

private lemma coord_mem_intervalUnion (m : ℕ) (y : OrderedTuple DoubleArrow (2 * m))
    (j : Fin (2 * m)) :
    y.1 j ∈ y.intervalUnion := by
  let i : Fin m := ⟨j.1 / 2, by omega⟩
  have h1 : finTwoMul i ≤ j := by change 2 * (j.1 / 2) ≤ j.1; omega
  have h2 : j ≤ finTwoMulAddOne i := by change j.1 ≤ 2 * (j.1 / 2) + 1; omega
  exact mem_iUnion.mpr ⟨i, y.2 h1, y.2 h2⟩

theorem isClopen_tupleSomeLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₀ : (0 : ℝ) < (r : ℝ)) :
    IsClopen (tupleSomeLeLower m r hr₀) := by
  have heq : tupleSomeLeLower m r hr₀ =
      ⋃ j : Fin (2 * m), (fun y : OrderedTuple DoubleArrow (2 * m) ↦ y.1 j) ⁻¹'
        Set.Iic (DoubleArrow.lower r hr₀) := by
    ext y
    simp [tupleSomeLeLower]
  rw [heq]
  exact isClopen_iUnion_of_finite fun j ↦
    (DoubleArrow.isClopen_Iic_lower r hr₀).preimage
      ((continuous_apply j).comp continuous_subtype_val)

theorem isClopen_tupleAllGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₁ : (r : ℝ) < 1) :
    IsClopen (tupleAllGeUpper m r hr₁) := by
  have heq : tupleAllGeUpper m r hr₁ =
      ⋂ j : Fin (2 * m), (fun y : OrderedTuple DoubleArrow (2 * m) ↦ y.1 j) ⁻¹'
        Set.Ici (DoubleArrow.upper r hr₁) := by
    ext y
    simp [tupleAllGeUpper]
  rw [heq]
  exact isClopen_iInter_of_finite fun j ↦
    (DoubleArrow.isClopen_Ici_upper r hr₁).preimage
      ((continuous_apply j).comp continuous_subtype_val)

theorem isClopen_tupleSomeGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₁ : (r : ℝ) < 1) :
    IsClopen (tupleSomeGeUpper m r hr₁) := by
  have heq : tupleSomeGeUpper m r hr₁ =
      ⋃ j : Fin (2 * m), (fun y : OrderedTuple DoubleArrow (2 * m) ↦ y.1 j) ⁻¹'
        Set.Ici (DoubleArrow.upper r hr₁) := by
    ext y
    simp [tupleSomeGeUpper]
  rw [heq]
  exact isClopen_iUnion_of_finite fun j ↦
    (DoubleArrow.isClopen_Ici_upper r hr₁).preimage
      ((continuous_apply j).comp continuous_subtype_val)

theorem isClopen_tupleAllLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1) (hr₀ : (0 : ℝ) < (r : ℝ)) :
    IsClopen (tupleAllLeLower m r hr₀) := by
  have heq : tupleAllLeLower m r hr₀ =
      ⋂ j : Fin (2 * m), (fun y : OrderedTuple DoubleArrow (2 * m) ↦ y.1 j) ⁻¹'
        Set.Iic (DoubleArrow.lower r hr₀) := by
    ext y
    simp [tupleAllLeLower]
  rw [heq]
  exact isClopen_iInter_of_finite fun j ↦
    (DoubleArrow.isClopen_Iic_lower r hr₀).preimage
      ((continuous_apply j).comp continuous_subtype_val)

/-- **Claim 4.9 (First Half)** (Section 4, p. 6, lines 309–315):
For $0 < r < 1$, the set
$U(r) = \bigcup_{j < 2m} \pi_j^{-1}([\langle 0, 1 \rangle, \langle r, 0 \rangle])$ is saturated
with respect to $\approx$: $p^{-1}(p''(U(r))) = U(r)$. -/
theorem preimage_mk_image_tupleSomeLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) :
    OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleSomeLeLower m r hr₀) =
      tupleSomeLeLower m r hr₀ := by
  ext x
  simp only [mem_preimage, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨y, ⟨j, hyj⟩, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem : y.1 j ∈ x.intervalUnion := hyx ▸ coord_mem_intervalUnion m y j
  obtain ⟨_, ⟨k, rfl⟩, hk₁, _⟩ := hmem
  exact ⟨finTwoMul k, hk₁.trans hyj⟩

/-- **Claim 4.9 (Second Half)** (Section 4, p. 6, lines 309–317):
For $0 < r < 1$, the set
$V(r) = \bigcap_{j < 2m} \pi_j^{-1}([\langle r, 1 \rangle, \langle 1, 0 \rangle])$ is saturated
with respect to $\approx$: $p^{-1}(p''(V(r))) = V(r)$. -/
theorem preimage_mk_image_tupleAllGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₁ : (r : ℝ) < 1) :
    OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleAllGeUpper m r hr₁) =
      tupleAllGeUpper m r hr₁ := by
  ext x
  simp only [mem_preimage, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ j ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem : x.1 j ∈ y.intervalUnion := hyx.symm ▸ coord_mem_intervalUnion m x j
  obtain ⟨_, ⟨k, rfl⟩, hk₁, _⟩ := hmem
  exact (hy (finTwoMul k)).trans hk₁

/-- Dual of **Claim 4.9 (First Half)**: for $0 < r < 1$, $U'(r)$ is saturated with respect to
$\approx$. -/
theorem preimage_mk_image_tupleSomeGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₁ : (r : ℝ) < 1) :
    OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleSomeGeUpper m r hr₁) =
      tupleSomeGeUpper m r hr₁ := by
  ext x
  simp only [mem_preimage, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨y, ⟨j, hyj⟩, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem : y.1 j ∈ x.intervalUnion := hyx ▸ coord_mem_intervalUnion m y j
  obtain ⟨_, ⟨k, rfl⟩, _, hk₂⟩ := hmem
  exact ⟨finTwoMulAddOne k, hyj.trans hk₂⟩

/-- Dual of **Claim 4.9 (Second Half)**: for $0 < r < 1$, $V'(r)$ is saturated with respect to
$\approx$. -/
theorem preimage_mk_image_tupleAllLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) :
    OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleAllLeLower m r hr₀) =
      tupleAllLeLower m r hr₀ := by
  ext x
  simp only [mem_preimage, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ j ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem : x.1 j ∈ y.intervalUnion := hyx.symm ▸ coord_mem_intervalUnion m x j
  obtain ⟨_, ⟨k, rfl⟩, _, hk₂⟩ := hmem
  exact hk₂.trans (hy (finTwoMulAddOne k))

theorem isClopen_image_tupleSomeLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) :
    IsClopen (OrderedTupleIntervalQuotient.mk '' tupleSomeLeLower m r hr₀) := by
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isClopen_preimage,
    preimage_mk_image_tupleSomeLeLower]
  exact isClopen_tupleSomeLeLower m r hr₀

theorem isClopen_image_tupleAllGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₁ : (r : ℝ) < 1) :
    IsClopen (OrderedTupleIntervalQuotient.mk '' tupleAllGeUpper m r hr₁) := by
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isClopen_preimage,
    preimage_mk_image_tupleAllGeUpper]
  exact isClopen_tupleAllGeUpper m r hr₁

theorem isClopen_image_tupleSomeGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₁ : (r : ℝ) < 1) :
    IsClopen (OrderedTupleIntervalQuotient.mk '' tupleSomeGeUpper m r hr₁) := by
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isClopen_preimage,
    preimage_mk_image_tupleSomeGeUpper]
  exact isClopen_tupleSomeGeUpper m r hr₁

theorem isClopen_image_tupleAllLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) :
    IsClopen (OrderedTupleIntervalQuotient.mk '' tupleAllLeLower m r hr₀) := by
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isClopen_preimage,
    preimage_mk_image_tupleAllLeLower]
  exact isClopen_tupleAllLeLower m r hr₀

theorem compl_image_tupleSomeLeLower (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) (hr₁ : (r : ℝ) < 1) :
    (OrderedTupleIntervalQuotient.mk '' tupleSomeLeLower m r hr₀)ᶜ =
      OrderedTupleIntervalQuotient.mk '' tupleAllGeUpper m r hr₁ := by
  ext q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  change x ∉ OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleSomeLeLower m r hr₀) ↔
    x ∈ OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleAllGeUpper m r hr₁)
  rw [preimage_mk_image_tupleSomeLeLower, preimage_mk_image_tupleAllGeUpper]
  simp only [tupleSomeLeLower, tupleAllGeUpper, mem_ofPred_eq, not_exists,
    le_lower_iff_not_upper_le r hr₀ hr₁, not_not]

theorem compl_image_tupleSomeGeUpper (m : ℕ) (r : Set.Icc (0 : ℝ) 1)
    (hr₀ : (0 : ℝ) < (r : ℝ)) (hr₁ : (r : ℝ) < 1) :
    (OrderedTupleIntervalQuotient.mk '' tupleSomeGeUpper m r hr₁)ᶜ =
      OrderedTupleIntervalQuotient.mk '' tupleAllLeLower m r hr₀ := by
  ext q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  change x ∉ OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleSomeGeUpper m r hr₁) ↔
    x ∈ OrderedTupleIntervalQuotient.mk ⁻¹'
      (OrderedTupleIntervalQuotient.mk '' tupleAllLeLower m r hr₀)
  rw [preimage_mk_image_tupleSomeGeUpper, preimage_mk_image_tupleAllLeLower]
  simp only [tupleSomeGeUpper, tupleAllLeLower, mem_ofPred_eq, not_exists,
    le_lower_iff_not_upper_le r hr₀ hr₁]

end Claim4_9

/-! ### 5. Claim 4.10: Equality of Accumulation Points of $\{P_a^* : a \in B\}$ and
$\{P_a^- : a \in B\}$ -/

section Claim4_10

open DoubleArrow

/-- If $g \colon \mathbb{A} \to \mathbb{A}$ is strictly monotone on
$J = [\langle u, 1 \rangle, \langle v, 0 \rangle]$ and
$\pi(g(\langle t, 0 \rangle)) = \pi(g(\langle t, 1 \rangle))$ for all $t \in B \subseteq (u, v)$,
then $t \mapsto \pi(g(\langle t, 0 \rangle))$ is injective on $B$
(Section 4, proof of Claim 4.10, p. 6, line 327). -/
theorem DoubleArrow.injOn_coord_lowerOfIoo_of_strictMonoOn
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {g : DoubleArrow → DoubleArrow}
    (hstrict : StrictMonoOn g (clopenInterval u v huv) ∨
      StrictAntiOn g (clopenInterval u v huv))
    {B : Set (Set.Ioo (u : ℝ) (v : ℝ))}
    (hcoord_eq : ∀ t ∈ B, (g (lowerOfIoo t)).coord = (g (upperOfIoo t)).coord) :
    InjOn (fun t : Set.Ioo (u : ℝ) (v : ℝ) ↦ (g (lowerOfIoo t)).coord) B := by
  have hlt_coord : ∀ {s t : Set.Ioo (u : ℝ) (v : ℝ)}, s ∈ B → t ∈ B → s < t →
      (g (lowerOfIoo s)).coord ≠ (g (lowerOfIoo t)).coord := by
    intro s t hsB _ hst heq
    have hs_mem₀ := lowerOfIoo_mem_clopenInterval huv s
    have hs_mem₁ := upperOfIoo_mem_clopenInterval huv s
    have ht_mem₀ := lowerOfIoo_mem_clopenInterval huv t
    rcases hstrict with hmono | hanti
    · have h1 : g (lowerOfIoo s) < g (upperOfIoo s) :=
        hmono hs_mem₀ hs_mem₁ (lowerOfIoo_lt_upperOfIoo s)
      have h2 : g (upperOfIoo s) < g (lowerOfIoo t) :=
        hmono hs_mem₁ ht_mem₀ (upperOfIoo_lt_lowerOfIoo_of_lt hst)
      have hc1 : (g (lowerOfIoo s)).coord = (g (upperOfIoo s)).coord := hcoord_eq s hsB
      have hc2 : (g (upperOfIoo s)).coord = (g (lowerOfIoo t)).coord := hc1.symm.trans heq
      have hs1 : (g (lowerOfIoo s)).side < (g (upperOfIoo s)).side :=
        (lt_iff.mp h1).elim (fun h ↦ (lt_irrefl _ (hc1 ▸ h)).elim) And.right
      have hs2 : (g (upperOfIoo s)).side < (g (lowerOfIoo t)).side :=
        (lt_iff.mp h2).elim (fun h ↦ (lt_irrefl _ (hc2 ▸ h)).elim) And.right
      revert hs1 hs2
      cases (g (lowerOfIoo s)).side <;> cases (g (upperOfIoo s)).side <;>
        cases (g (lowerOfIoo t)).side <;> decide
    · have h1 : g (upperOfIoo s) < g (lowerOfIoo s) :=
        hanti hs_mem₀ hs_mem₁ (lowerOfIoo_lt_upperOfIoo s)
      have h2 : g (lowerOfIoo t) < g (upperOfIoo s) :=
        hanti hs_mem₁ ht_mem₀ (upperOfIoo_lt_lowerOfIoo_of_lt hst)
      have hc1 : (g (lowerOfIoo s)).coord = (g (upperOfIoo s)).coord := hcoord_eq s hsB
      have hc2 : (g (lowerOfIoo t)).coord = (g (upperOfIoo s)).coord := heq.symm.trans hc1
      have hs1 : (g (upperOfIoo s)).side < (g (lowerOfIoo s)).side :=
        (lt_iff.mp h1).elim (fun h ↦ (lt_irrefl _ (hc1.symm ▸ h)).elim) And.right
      have hs2 : (g (lowerOfIoo t)).side < (g (upperOfIoo s)).side :=
        (lt_iff.mp h2).elim (fun h ↦ (lt_irrefl _ (hc2 ▸ h)).elim) And.right
      revert hs1 hs2
      cases (g (lowerOfIoo s)).side <;> cases (g (upperOfIoo s)).side <;>
        cases (g (lowerOfIoo t)).side <;> decide
  intro s hsB t htB heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact hlt_coord hsB htB hst heq
  · exact hlt_coord htB hsB hts heq.symm

private lemma exists_clopenInterval_pi_subset {n : ℕ} {W : Set (Fin n → DoubleArrow)}
    (hW : IsOpen W) {P : Fin n → DoubleArrow} (hPW : P ∈ W) :
    ∃ (c d : Fin n → Set.Icc (0 : ℝ) 1) (hcd : ∀ j : Fin n, (c j : ℝ) < (d j : ℝ)),
      (∀ j : Fin n, P j ∈ clopenInterval (c j) (d j) (hcd j)) ∧
      (Set.pi Set.univ fun j ↦ clopenInterval (c j) (d j) (hcd j)) ⊆ W := by
  obtain ⟨I, V, hV, hVW⟩ := isOpen_pi_iff.mp hW P hPW
  have hex : ∀ j : Fin n, ∃ (c d : Set.Icc (0 : ℝ) 1) (hcd : (c : ℝ) < (d : ℝ)),
      P j ∈ clopenInterval c d hcd ∧ (j ∈ I → clopenInterval c d hcd ⊆ V j) := fun j ↦ by
    by_cases hj : j ∈ I
    · obtain ⟨c, d, hcd, hPj, hsub⟩ := exists_clopenInterval_subset (hV j hj).1 (hV j hj).2
      exact ⟨c, d, hcd, hPj, fun _ ↦ hsub⟩
    · exact ⟨0, 1, zero_lt_one, by simp, fun h ↦ (hj h).elim⟩
  choose c d hcd hmem hsub using hex
  exact ⟨c, d, hcd, hmem, fun y hy ↦ hVW fun j hj ↦ hsub j hj (hy j trivial)⟩

private lemma infinite_nhds_of_infinite_nhds_of_agree_off
    {n : ℕ} {ι : Type*} {B : Set ι} {f g : ι → Fin n → DoubleArrow} {jStar : Fin n}
    (h_off : ∀ a ∈ B, ∀ j : Fin n, j ≠ jStar → f a j = g a j)
    (h_coord : ∀ a ∈ B, (f a jStar).coord = (g a jStar).coord)
    (h_inj : InjOn (fun a : ι ↦ (f a jStar).coord) B)
    {P : Fin n → DoubleArrow}
    (hf : ∀ W : Set (Fin n → DoubleArrow), IsOpen W → P ∈ W → {a ∈ B | f a ∈ W}.Infinite)
    {W : Set (Fin n → DoubleArrow)} (hW : IsOpen W) (hPW : P ∈ W) :
    {a ∈ B | g a ∈ W}.Infinite := by
  obtain ⟨c, d, hcd, hP_mem, hbox_sub⟩ := exists_clopenInterval_pi_subset hW hPW
  let Box : Set (Fin n → DoubleArrow) :=
    Set.pi Set.univ fun j ↦ clopenInterval (c j) (d j) (hcd j)
  have hBox_open : IsOpen Box :=
    isOpen_set_pi finite_univ fun j _ ↦ isOpen_clopenInterval (c j) (d j) (hcd j)
  have hP_Box : P ∈ Box := fun j _ ↦ hP_mem j
  have hB'_inf : {a ∈ B | f a ∈ Box}.Infinite := hf Box hBox_open hP_Box
  let Ec : Set ι := {a ∈ B | (f a jStar).coord = c jStar}
  let Ed : Set ι := {a ∈ B | (f a jStar).coord = d jStar}
  have hEc_sub : Ec.Subsingleton :=
    fun a₁ ha₁ a₂ ha₂ ↦ h_inj ha₁.1 ha₂.1 (ha₁.2.trans ha₂.2.symm)
  have hEd_sub : Ed.Subsingleton :=
    fun a₁ ha₁ a₂ ha₂ ↦ h_inj ha₁.1 ha₂.1 (ha₁.2.trans ha₂.2.symm)
  have hE_fin : (Ec ∪ Ed).Finite := hEc_sub.finite.union hEd_sub.finite
  have hB''_inf : ({a ∈ B | f a ∈ Box} \ (Ec ∪ Ed)).Infinite := hB'_inf.sdiff hE_fin
  refine hB''_inf.mono ?_
  rintro a ⟨⟨haB, hfa_Box⟩, haE⟩
  refine ⟨haB, hbox_sub fun j _ ↦ ?_⟩
  rcases eq_or_ne j jStar with rfl | hj
  · have hmem_Icc := coord_mem_Icc_of_mem_clopenInterval (hfa_Box j trivial)
    have hne_c : (f a j).coord ≠ c j := fun h ↦ haE (Or.inl ⟨haB, h⟩)
    have hne_d : (f a j).coord ≠ d j := fun h ↦ haE (Or.inr ⟨haB, h⟩)
    have hlt_c : (c j : ℝ) < ((g a j).coord : ℝ) := by
      rw [← h_coord a haB]
      exact Subtype.coe_lt_coe.mpr (lt_of_le_of_ne hmem_Icc.1 hne_c.symm)
    have hlt_d : ((g a j).coord : ℝ) < (d j : ℝ) := by
      rw [← h_coord a haB]
      exact Subtype.coe_lt_coe.mpr (lt_of_le_of_ne hmem_Icc.2 hne_d)
    exact mem_clopenInterval_of_coord_mem_Ioo (hcd j) hlt_c hlt_d
  · rw [← h_off a haB j hj]
    exact hfa_Box j trivial

/-- **Claim 4.10 (Indexed Neighborhood Form)** (Section 4, p. 6, lines 321–328):
Let $\alpha \colon \mathbb{A} \to \mathbb{A}^n$, $j^* \in \mathrm{Fin}\,n$, and
$B \subseteq (u, v)$ be such that $\alpha_{j^*}$ is strictly monotone on
$J = [\langle u, 1 \rangle, \langle v, 0 \rangle]$ and
$\pi(\alpha_{j^*}(\langle t, 0 \rangle)) = \pi(\alpha_{j^*}(\langle t, 1 \rangle))$ for all
$t \in B$. For each $t \in (u, v)$, let $P_t^- = \alpha(\langle t, 0 \rangle)$ and
$P_t^* = \mathrm{Function.update}\ (\alpha(\langle t, 0 \rangle))\ j^*\
(\alpha_{j^*}(\langle t, 1 \rangle))$. Then any point $P \in \mathbb{A}^n$ has every open
neighborhood meeting $\{P_t^* : t \in B\}$ in infinitely many indices $t \in B$ if and only if
every open neighborhood of $P$ meets $\{P_t^- : t \in B\}$ in infinitely many indices $t \in B$. -/
theorem infinite_nhds_update_iff_infinite_nhds
    {n : ℕ} {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {α : DoubleArrow → Fin n → DoubleArrow} {jStar : Fin n}
    (hstrict : StrictMonoOn (fun x ↦ α x jStar) (clopenInterval u v huv) ∨
      StrictAntiOn (fun x ↦ α x jStar) (clopenInterval u v huv))
    {B : Set (Set.Ioo (u : ℝ) (v : ℝ))}
    (hcoord_eq : ∀ t ∈ B, (α (lowerOfIoo t) jStar).coord = (α (upperOfIoo t) jStar).coord)
    (P : Fin n → DoubleArrow) :
    (∀ W : Set (Fin n → DoubleArrow), IsOpen W → P ∈ W →
      {t ∈ B | Function.update (α (lowerOfIoo t)) jStar (α (upperOfIoo t) jStar) ∈ W}.Infinite) ↔
    (∀ W : Set (Fin n → DoubleArrow), IsOpen W → P ∈ W →
      {t ∈ B | α (lowerOfIoo t) ∈ W}.Infinite) := by
  let f : Set.Ioo (u : ℝ) (v : ℝ) → Fin n → DoubleArrow :=
    fun t ↦ Function.update (α (lowerOfIoo t)) jStar (α (upperOfIoo t) jStar)
  let g : Set.Ioo (u : ℝ) (v : ℝ) → Fin n → DoubleArrow :=
    fun t ↦ α (lowerOfIoo t)
  have h_off_fg : ∀ t ∈ B, ∀ j : Fin n, j ≠ jStar → f t j = g t j :=
    fun t _ j hj ↦ Function.update_of_ne hj _ _
  have h_coord_fg : ∀ t ∈ B, (f t jStar).coord = (g t jStar).coord := fun t htB ↦ by
    dsimp [f, g]
    rw [Function.update_self, hcoord_eq t htB]
  have h_inj_g : InjOn (fun t : Set.Ioo (u : ℝ) (v : ℝ) ↦ (g t jStar).coord) B :=
    injOn_coord_lowerOfIoo_of_strictMonoOn huv hstrict hcoord_eq
  have h_inj_f : InjOn (fun t : Set.Ioo (u : ℝ) (v : ℝ) ↦ (f t jStar).coord) B := by
    intro s hsB t htB heq
    apply h_inj_g hsB htB
    dsimp at heq ⊢
    rw [← h_coord_fg s hsB, ← h_coord_fg t htB, heq]
  exact ⟨fun hf W hW hPW ↦
      infinite_nhds_of_infinite_nhds_of_agree_off h_off_fg h_coord_fg h_inj_f hf hW hPW,
    fun hg W hW hPW ↦
      infinite_nhds_of_infinite_nhds_of_agree_off
        (fun t ht j hj ↦ (h_off_fg t ht j hj).symm)
        (fun t ht ↦ (h_coord_fg t ht).symm) h_inj_g hg hW hPW⟩

private lemma accPt_principal_iff_infinite_open_nhds {X : Type*} [TopologicalSpace X] [T1Space X]
    {x : X} {S : Set X} :
    AccPt x (𝓟 S) ↔ ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ S).Infinite := by
  rw [accPt_iff_nhds]
  constructor
  · intro hacc U hU hxU hfin
    have hF_closed : IsClosed ((U ∩ S) \ {x}) := hfin.sdiff.isClosed
    have hU'_open : IsOpen (U \ ((U ∩ S) \ {x})) := hU.sdiff hF_closed
    have hxU' : x ∈ U \ ((U ∩ S) \ {x}) := ⟨hxU, fun h ↦ h.2 rfl⟩
    obtain ⟨y, ⟨⟨hyU, hynotF⟩, hyS⟩, hyx⟩ := hacc _ (hU'_open.mem_nhds hxU')
    exact hynotF ⟨⟨hyU, hyS⟩, hyx⟩
  · intro hinf V hV
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV
    obtain ⟨y, ⟨hyU, hyS⟩, hyx⟩ := ((hinf U hU_open hxU).sdiff (finite_singleton x)).nonempty
    exact ⟨y, ⟨hUV hyU, hyS⟩, hyx⟩

/-- **Claim 4.10 (`AccPt` Form)** (Section 4, p. 6, lines 321–328):
Under the hypotheses of Claim 4.10, the sets $\{P_t^* : t \in B\}$ and $\{P_t^- : t \in B\}$ have
the exact same accumulation points (`AccPt P (𝓟 ...)`) in $\mathbb{A}^n$. -/
theorem accPt_image_update_iff_accPt_image
    {n : ℕ} {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {α : DoubleArrow → Fin n → DoubleArrow} {jStar : Fin n}
    (hstrict : StrictMonoOn (fun x ↦ α x jStar) (clopenInterval u v huv) ∨
      StrictAntiOn (fun x ↦ α x jStar) (clopenInterval u v huv))
    {B : Set (Set.Ioo (u : ℝ) (v : ℝ))}
    (hcoord_eq : ∀ t ∈ B, (α (lowerOfIoo t) jStar).coord = (α (upperOfIoo t) jStar).coord)
    (P : Fin n → DoubleArrow) :
    AccPt P (𝓟 ((fun t ↦ Function.update (α (lowerOfIoo t)) jStar (α (upperOfIoo t) jStar)) '' B)) ↔
      AccPt P (𝓟 ((fun t ↦ α (lowerOfIoo t)) '' B)) := by
  let f : Set.Ioo (u : ℝ) (v : ℝ) → Fin n → DoubleArrow :=
    fun t ↦ Function.update (α (lowerOfIoo t)) jStar (α (upperOfIoo t) jStar)
  let g : Set.Ioo (u : ℝ) (v : ℝ) → Fin n → DoubleArrow :=
    fun t ↦ α (lowerOfIoo t)
  have h_inj_coord : InjOn (fun t : Set.Ioo (u : ℝ) (v : ℝ) ↦ (g t jStar).coord) B :=
    injOn_coord_lowerOfIoo_of_strictMonoOn huv hstrict hcoord_eq
  have h_inj_g : InjOn g B := fun s hsB t htB heq ↦
    h_inj_coord hsB htB (congrArg (fun w : Fin n → DoubleArrow ↦ (w jStar).coord) heq)
  have h_inj_f : InjOn f B := fun s hsB t htB heq ↦ by
    apply h_inj_coord hsB htB
    have h1 : (f s jStar).coord = (f t jStar).coord :=
      congrArg (fun w : Fin n → DoubleArrow ↦ (w jStar).coord) heq
    dsimp [f] at h1
    rw [Function.update_self, Function.update_self, ← hcoord_eq s hsB, ← hcoord_eq t htB] at h1
    exact h1
  have hacc_iff : ∀ {h : Set.Ioo (u : ℝ) (v : ℝ) → Fin n → DoubleArrow}, InjOn h B →
      (AccPt P (𝓟 (h '' B)) ↔
        ∀ W : Set (Fin n → DoubleArrow), IsOpen W → P ∈ W → {t ∈ B | h t ∈ W}.Infinite) := by
    intro h hinj
    rw [accPt_principal_iff_infinite_open_nhds]
    constructor
    · intro hacc W hW hPW
      have hinf : (W ∩ h '' B).Infinite := hacc W hW hPW
      have hsub : W ∩ h '' B ⊆ h '' {t ∈ B | h t ∈ W} := by
        rintro _ ⟨hwW, t, htB, rfl⟩
        exact ⟨t, ⟨htB, hwW⟩, rfl⟩
      exact (hinf.mono hsub).of_image
    · intro hinf W hW hPW
      have hW_inf : {t ∈ B | h t ∈ W}.Infinite := hinf W hW hPW
      have himg_inf : (h '' {t ∈ B | h t ∈ W}).Infinite :=
        hW_inf.image (hinj.mono fun _ ht ↦ ht.1)
      refine himg_inf.mono ?_
      rintro _ ⟨t, ⟨htB, htW⟩, rfl⟩
      exact ⟨htW, t, htB, rfl⟩
  rw [hacc_iff h_inj_f, hacc_iff h_inj_g]
  exact infinite_nhds_update_iff_infinite_nhds huv hstrict hcoord_eq P

end Claim4_10

/-! ### 6. Selection of $[x_a]$, Pigeonhole Refinement, and Proof of Theorem 1.3 (`\label{main4}`)
-/

section MainTheorem4

open DoubleArrow

private lemma eq_lower_or_eq_upper_of_coord_eq {c : Set.Icc (0 : ℝ) 1}
    (hc₀ : (0 : ℝ) < (c : ℝ)) (hc₁ : (c : ℝ) < 1) {z : DoubleArrow} (hz : z.coord = c) :
    z = lower c hc₀ ∨ z = upper c hc₁ := by
  cases hside : z.side
  · exact Or.inl (DoubleArrow.ext hz hside)
  · exact Or.inr (DoubleArrow.ext hz hside)

private lemma intervalUnion_subset_pair_of_forall_coord_eq {m : ℕ}
    {x : OrderedTuple DoubleArrow (2 * m)} {c : Set.Icc (0 : ℝ) 1}
    (hc₀ : (0 : ℝ) < (c : ℝ)) (hc₁ : (c : ℝ) < 1)
    (hcoord : ∀ l : Fin (2 * m), (x.1 l).coord = c) :
    x.intervalUnion ⊆ ({lower c hc₀, upper c hc₁} : Set DoubleArrow) := by
  intro z hz
  obtain ⟨_, ⟨i, rfl⟩, hz₁, hz₂⟩ := hz
  have h1 : c ≤ z.coord := by
    rw [← hcoord (finTwoMul i)]
    exact coord_le_of_le hz₁
  have h2 : z.coord ≤ c := by
    rw [← hcoord (finTwoMulAddOne i)]
    exact coord_le_of_le hz₂
  exact eq_lower_or_eq_upper_of_coord_eq hc₀ hc₁ (le_antisymm h2 h1)

private lemma intervalUnion_eq_singleton_or_pair_of_forall_coord_eq {m : ℕ} (hm : 1 ≤ m)
    {x : OrderedTuple DoubleArrow (2 * m)} {c : Set.Icc (0 : ℝ) 1}
    (hc₀ : (0 : ℝ) < (c : ℝ)) (hc₁ : (c : ℝ) < 1)
    (hcoord : ∀ l : Fin (2 * m), (x.1 l).coord = c) :
    x.intervalUnion = {lower c hc₀} ∨
    x.intervalUnion = {upper c hc₁} ∨
    x.intervalUnion = {lower c hc₀, upper c hc₁} := by
  set p₀ := lower c hc₀
  set p₁ := upper c hc₁
  have hsub : x.intervalUnion ⊆ {p₀, p₁} :=
    intervalUnion_subset_pair_of_forall_coord_eq hc₀ hc₁ hcoord
  have hne : x.intervalUnion.Nonempty := x.intervalUnion_nonempty hm
  by_cases hp₀ : p₀ ∈ x.intervalUnion
  · by_cases hp₁ : p₁ ∈ x.intervalUnion
    · right; right
      refine Subset.antisymm hsub ?_
      rintro z (rfl | rfl) <;> assumption
    · left
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hp₀)
      rcases hsub hz with rfl | rfl
      · rfl
      · exact (hp₁ hz).elim
  · right; left
    obtain ⟨w, hw⟩ := hne
    have hp₁ : p₁ ∈ x.intervalUnion := by
      rcases hsub hw with rfl | rfl
      · exact (hp₀ hw).elim
      · exact hw
    refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hp₁)
    rcases hsub hz with rfl | rfl
    · exact (hp₀ hz).elim
    · rfl

/-- For each $t \in (u, v) \setminus C$ where $\alpha_{j_0}(\langle t, 0 \rangle) \neq
\alpha_{j_0}(\langle t, 1 \rangle)$ and $\alpha_{j_1}(\langle t, 0 \rangle) \neq
\alpha_{j_1}(\langle t, 1 \rangle)$ ($j_0 \neq j_1$), among the two points
$P_t^+ = \mathrm{Function.update}\ (\alpha(\langle t, 0 \rangle))\ j_0\
(\alpha_{j_0}(\langle t, 1 \rangle))$ and
$Q_t^- = \mathrm{Function.update}\ (\alpha(\langle t, 0 \rangle))\ j_1\
(\alpha_{j_1}(\langle t, 1 \rangle))$, there exist $j^* \in \{j_0, j_1\}$, a representative
$x_t \in \Delta_{2m}(\mathbb{A})$, and a coordinate $\ell_t \in \mathrm{Fin}(2m)$ such that
$h([x_t]) = \mathrm{Function.update}\ (\alpha(\langle t, 0 \rangle))\ j^*\
(\alpha_{j^*}(\langle t, 1 \rangle))$ and $\pi(x_t(\ell_t)) \neq t$
(Section 4, proof of Theorem 1.3, p. 6, lines 299–305). -/
private lemma exists_rep_coord_ne_of_four_corners {m : ℕ} (hm : 1 ≤ m)
    (h : OrderedTupleIntervalQuotient DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow))
    {u v : Set.Icc (0 : ℝ) 1} {j₀ j₁ : Fin (2 * m)} (hj₀₁ : j₀ ≠ j₁)
    (t : Set.Ioo (u : ℝ) (v : ℝ))
    (hne₀ : h (diagonalIntervalQuotient m (lowerOfIoo t)) j₀ ≠
      h (diagonalIntervalQuotient m (upperOfIoo t)) j₀)
    (hne₁ : h (diagonalIntervalQuotient m (lowerOfIoo t)) j₁ ≠
      h (diagonalIntervalQuotient m (upperOfIoo t)) j₁) :
    ∃ (b : Bool) (x : OrderedTuple DoubleArrow (2 * m)) (l : Fin (2 * m)),
      h (OrderedTupleIntervalQuotient.mk x) =
        Function.update (h (diagonalIntervalQuotient m (lowerOfIoo t)))
          (if b then j₀ else j₁)
          (h (diagonalIntervalQuotient m (upperOfIoo t)) (if b then j₀ else j₁)) ∧
      (x.1 l).coord ≠ ofIooCoord t := by
  let α : DoubleArrow → Fin (2 * m) → DoubleArrow :=
    fun p ↦ h (diagonalIntervalQuotient m p)
  let p₀ := lowerOfIoo t
  let p₁ := upperOfIoo t
  let Pplus : Fin (2 * m) → DoubleArrow := Function.update (α p₀) j₀ (α p₁ j₀)
  let Qminus : Fin (2 * m) → DoubleArrow := Function.update (α p₀) j₁ (α p₁ j₁)
  obtain ⟨x₁, hx₁⟩ := Quotient.mk_surjective (h.symm Pplus)
  obtain ⟨x₂, hx₂⟩ := Quotient.mk_surjective (h.symm Qminus)
  have hhx₁ : h (OrderedTupleIntervalQuotient.mk x₁) = Pplus := by
    change h (Quotient.mk _ x₁) = Pplus
    rw [hx₁, h.apply_symm_apply]
  have hhx₂ : h (OrderedTupleIntervalQuotient.mk x₂) = Qminus := by
    change h (Quotient.mk _ x₂) = Qminus
    rw [hx₂, h.apply_symm_apply]
  by_cases h1 : ∃ l : Fin (2 * m), (x₁.1 l).coord ≠ ofIooCoord t
  · obtain ⟨l, hl⟩ := h1
    exact ⟨true, x₁, l, by simpa [Pplus, α, p₀, p₁] using hhx₁, hl⟩
  · push Not at h1
    by_cases h2 : ∃ l : Fin (2 * m), (x₂.1 l).coord ≠ ofIooCoord t
    · obtain ⟨l, hl⟩ := h2
      exact ⟨false, x₂, l, by simpa [Qminus, α, p₀, p₁] using hhx₂, hl⟩
    · push Not at h2
      exfalso
      have ht₀ : (0 : ℝ) < (ofIooCoord t : ℝ) := lt_of_le_of_lt u.2.1 t.2.1
      have ht₁ : (ofIooCoord t : ℝ) < 1 := lt_of_lt_of_le t.2.2 v.2.2
      have hx₁_cases := intervalUnion_eq_singleton_or_pair_of_forall_coord_eq hm ht₀ ht₁ h1
      have hx₂_cases := intervalUnion_eq_singleton_or_pair_of_forall_coord_eq hm ht₀ ht₁ h2
      have hx₁_not_p₀ : x₁.intervalUnion ≠ {p₀} := by
        intro heq
        have hmk : OrderedTupleIntervalQuotient.mk x₁ = diagonalIntervalQuotient m p₀ := by
          rw [diagonalIntervalQuotient_def, OrderedTupleIntervalQuotient.mk_eq_mk_iff,
            OrderedTuple.intervalUnion_const hm, heq]
        have hP : Pplus = α p₀ := hhx₁.symm.trans (congrArg h hmk)
        have hj₀_eq : Pplus j₀ = α p₀ j₀ := congrFun hP j₀
        dsimp [Pplus] at hj₀_eq
        rw [Function.update_self] at hj₀_eq
        exact hne₀ hj₀_eq.symm
      have hx₁_not_p₁ : x₁.intervalUnion ≠ {p₁} := by
        intro heq
        have hmk : OrderedTupleIntervalQuotient.mk x₁ = diagonalIntervalQuotient m p₁ := by
          rw [diagonalIntervalQuotient_def, OrderedTupleIntervalQuotient.mk_eq_mk_iff,
            OrderedTuple.intervalUnion_const hm, heq]
        have hP : Pplus = α p₁ := hhx₁.symm.trans (congrArg h hmk)
        have hj₁_eq : Pplus j₁ = α p₁ j₁ := congrFun hP j₁
        dsimp [Pplus] at hj₁_eq
        rw [Function.update_of_ne hj₀₁.symm] at hj₁_eq
        exact hne₁ hj₁_eq
      have hx₂_not_p₀ : x₂.intervalUnion ≠ {p₀} := by
        intro heq
        have hmk : OrderedTupleIntervalQuotient.mk x₂ = diagonalIntervalQuotient m p₀ := by
          rw [diagonalIntervalQuotient_def, OrderedTupleIntervalQuotient.mk_eq_mk_iff,
            OrderedTuple.intervalUnion_const hm, heq]
        have hQ : Qminus = α p₀ := hhx₂.symm.trans (congrArg h hmk)
        have hj₁_eq : Qminus j₁ = α p₀ j₁ := congrFun hQ j₁
        dsimp [Qminus] at hj₁_eq
        rw [Function.update_self] at hj₁_eq
        exact hne₁ hj₁_eq.symm
      have hx₂_not_p₁ : x₂.intervalUnion ≠ {p₁} := by
        intro heq
        have hmk : OrderedTupleIntervalQuotient.mk x₂ = diagonalIntervalQuotient m p₁ := by
          rw [diagonalIntervalQuotient_def, OrderedTupleIntervalQuotient.mk_eq_mk_iff,
            OrderedTuple.intervalUnion_const hm, heq]
        have hQ : Qminus = α p₁ := hhx₂.symm.trans (congrArg h hmk)
        have hj₀_eq : Qminus j₀ = α p₁ j₀ := congrFun hQ j₀
        dsimp [Qminus] at hj₀_eq
        rw [Function.update_of_ne hj₀₁] at hj₀_eq
        exact hne₀ hj₀_eq
      have hx₁_pair : x₁.intervalUnion = {p₀, p₁} := by
        rcases hx₁_cases with h | h | h
        · exact (hx₁_not_p₀ h).elim
        · exact (hx₁_not_p₁ h).elim
        · exact h
      have hx₂_pair : x₂.intervalUnion = {p₀, p₁} := by
        rcases hx₂_cases with h | h | h
        · exact (hx₂_not_p₀ h).elim
        · exact (hx₂_not_p₁ h).elim
        · exact h
      have hmk_eq : OrderedTupleIntervalQuotient.mk x₁ = OrderedTupleIntervalQuotient.mk x₂ :=
        OrderedTupleIntervalQuotient.mk_eq_mk_iff.mpr (hx₁_pair.trans hx₂_pair.symm)
      have hPQ : Pplus = Qminus := hhx₁.symm.trans ((congrArg h hmk_eq).trans hhx₂)
      have hj₀_eq : Pplus j₀ = Qminus j₀ := congrFun hPQ j₀
      dsimp [Pplus, Qminus] at hj₀_eq
      rw [Function.update_self, Function.update_of_ne hj₀₁] at hj₀_eq
      exact hne₀ hj₀_eq.symm

private lemma exists_rat_Ioo_zero_one_sep {u v : Set.Icc (0 : ℝ) 1}
    (t : Set.Ioo (u : ℝ) (v : ℝ)) {c : Set.Icc (0 : ℝ) 1} (hne : c ≠ ofIooCoord t) :
    ∃ (dir : Bool) (q : {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}),
      if dir then (c : ℝ) < (q.1 : ℝ) ∧ (q.1 : ℝ) < (t : ℝ)
      else (t : ℝ) < (q.1 : ℝ) ∧ (q.1 : ℝ) < (c : ℝ) := by
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    have hq₀ : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt c.2.1 hq₁
    have hq_one : (q : ℝ) < 1 := hq₂.trans_le (t.2.2.le.trans v.2.2)
    exact ⟨true, ⟨q, hq₀, hq_one⟩, hq₁, hq₂⟩
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt
    have hq₀ : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (u.2.1.trans t.2.1.le) hq₁
    have hq_one : (q : ℝ) < 1 := hq₂.trans_le c.2.2
    exact ⟨false, ⟨q, hq₀, hq_one⟩, hq₁, hq₂⟩

/-- Uncountable pigeonhole principle: if $A \subseteq (u, v)$ is the complement of a countable
set $C \subseteq (u, v)$ ($u < v$) and $\Phi \colon A \to I$ maps $A$ into a countable index type
$I$, then some fiber $\{t \in A : \Phi(t) = i\}$ is infinite
(Section 4, proof of Theorem 1.3, p. 6, line 305). -/
private lemma exists_infinite_fiber_of_compl_countable
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    {C : Set (Set.Ioo (u : ℝ) (v : ℝ))} (hC : C.Countable)
    {I : Type*} [Countable I] (Φ : ↥Cᶜ → I) :
    ∃ i : I, {t : Set.Ioo (u : ℝ) (v : ℝ) | ∃ ht : t ∈ Cᶜ, Φ ⟨t, ht⟩ = i}.Infinite := by
  by_contra! hfin
  have hCc_cnt : Cᶜ.Countable := by
    have hcov : Cᶜ = ⋃ i : I, {t : Set.Ioo (u : ℝ) (v : ℝ) | ∃ ht : t ∈ Cᶜ, Φ ⟨t, ht⟩ = i} := by
      ext t
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ht ↦ ⟨Φ ⟨t, ht⟩, ht, rfl⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcov]
    exact countable_iUnion fun i ↦ (hfin i).countable
  have huniv_cnt : (Set.univ : Set (Set.Ioo (u : ℝ) (v : ℝ))).Countable := by
    rw [← union_compl_self C]
    exact hC.union hCc_cnt
  have hcard : #(Set.Ioo (u : ℝ) (v : ℝ)) ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_univ]
    exact Cardinal.le_aleph0_iff_set_countable.mpr huniv_cnt
  rw [Cardinal.mk_Ioo_real huv] at hcard
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard

/-- Compactness accumulation-point existence: for any infinite index set $B$ and any family
$y \colon \iota \to X$ in a compact space $X$, there exists a point $q \in X$ every open
neighborhood of which contains $y(t)$ for infinitely many $t \in B$
(Section 4, proof of Theorem 1.3, p. 6, line 319). -/
private lemma exists_forever_infinite_nhds_of_infinite {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] {B : Set ι} (hB : B.Infinite) (y : ι → X) :
    ∃ q : X, ∀ U : Set X, IsOpen U → q ∈ U → {t ∈ B | y t ∈ U}.Infinite := by
  by_contra! hnot
  choose U hU_open hqU hU_fin using hnot
  have hcov : (Set.univ : Set X) ⊆ ⋃ q : X, U q :=
    fun q _ ↦ mem_iUnion.mpr ⟨q, hqU q⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  have hB_sub : B ⊆ ⋃ q ∈ s, {t ∈ B | y t ∈ U q} := by
    intro t htB
    obtain ⟨q, hqs, hyt⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (y t)))
    exact mem_iUnion₂.mpr ⟨q, hqs, htB, hyt⟩
  exact hB ((s.finite_toSet.biUnion fun q _ ↦ hU_fin q).subset hB_sub)

/-- For $m \ge 1$, the quotient space $\Delta_{2m}(\mathbb{A})/{\approx}$ is not homeomorphic to
$\mathbb{A}^{2m}$ (Section 4, proof of Theorem 1.3, p. 6, lines 290–331). -/
theorem not_nonempty_intervalQuotient_homeomorph_pi {m : ℕ} (hm : 1 ≤ m) :
    ¬ Nonempty (OrderedTupleIntervalQuotient DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow)) := by
  rintro ⟨h⟩
  let α : DoubleArrow → Fin (2 * m) → DoubleArrow :=
    fun p ↦ h (diagonalIntervalQuotient m p)
  obtain ⟨u, v, huv, j₀, j₁, hj₀₁, hstrict₀, hstrict₁⟩ :=
    exists_two_strictMonoOn_coords_of_homeomorph hm h
  obtain ⟨C, hC_cnt, hC_spec⟩ :=
    exists_countable_coord_eq_of_strictMonoOn_pair huv hstrict₀ hstrict₁
  have hcorner : ∀ a : ↥Cᶜ,
      ∃ (b : Bool) (x : OrderedTuple DoubleArrow (2 * m)) (l : Fin (2 * m)),
        h (OrderedTupleIntervalQuotient.mk x) =
          Function.update (α (lowerOfIoo a.1))
            (if b then j₀ else j₁) (α (upperOfIoo a.1) (if b then j₀ else j₁)) ∧
        (x.1 l).coord ≠ ofIooCoord a.1 := by
    intro a
    have ha := hC_spec a.1 a.2
    have hne₀ : α (lowerOfIoo a.1) j₀ ≠ α (upperOfIoo a.1) j₀ :=
      fun heq ↦ ha.1.2 (congrArg DoubleArrow.side heq)
    have hne₁ : α (lowerOfIoo a.1) j₁ ≠ α (upperOfIoo a.1) j₁ :=
      fun heq ↦ ha.2.2 (congrArg DoubleArrow.side heq)
    exact exists_rep_coord_ne_of_four_corners hm h hj₀₁ a.1 hne₀ hne₁
  choose bSel xSel lSel hhxSel hneSel using hcorner
  choose dirSel qSel hsepSel using fun a : ↥Cᶜ ↦
    exists_rat_Ioo_zero_one_sep a.1 (hneSel a)
  let I := Bool × Fin (2 * m) × Bool × {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}
  let Φ : ↥Cᶜ → I := fun a ↦ (bSel a, lSel a, dirSel a, qSel a)
  obtain ⟨⟨bStar, lStar, dirStar, qStar⟩, hB_inf⟩ :=
    exists_infinite_fiber_of_compl_countable huv hC_cnt Φ
  set B : Set (Set.Ioo (u : ℝ) (v : ℝ)) :=
    {t : Set.Ioo (u : ℝ) (v : ℝ) |
      ∃ ht : t ∈ Cᶜ, Φ ⟨t, ht⟩ = (bStar, lStar, dirStar, qStar)}
  let jStar : Fin (2 * m) := if bStar then j₀ else j₁
  have hstrict_jStar :
      StrictMonoOn (fun p ↦ α p jStar) (clopenInterval u v huv) ∨
        StrictAntiOn (fun p ↦ α p jStar) (clopenInterval u v huv) := by
    dsimp [jStar]
    split_ifs <;> assumption
  have hcoord_jStar :
      ∀ t ∈ B, (α (lowerOfIoo t) jStar).coord = (α (upperOfIoo t) jStar).coord := by
    rintro t ⟨htC, -⟩
    have ht := hC_spec t htC
    dsimp [jStar]
    split_ifs
    · exact ht.1.1
    · exact ht.2.1
  let r : Set.Icc (0 : ℝ) 1 := ⟨(qStar.1 : ℝ), qStar.2.1.le, qStar.2.2.le⟩
  have hr₀ : (0 : ℝ) < (r : ℝ) := qStar.2.1
  have hr₁ : (r : ℝ) < 1 := qStar.2.2
  let y : Set.Ioo (u : ℝ) (v : ℝ) → OrderedTupleIntervalQuotient DoubleArrow m :=
    fun t ↦ diagonalIntervalQuotient m (lowerOfIoo t)
  have : CompactSpace (OrderedTupleIntervalQuotient DoubleArrow m) :=
    OrderedTupleIntervalQuotient.compactSpace m
  obtain ⟨q, hq_acc⟩ := exists_forever_infinite_nhds_of_infinite hB_inf y
  let P : Fin (2 * m) → DoubleArrow := h q
  have hP_acc_minus :
      ∀ W : Set (Fin (2 * m) → DoubleArrow), IsOpen W → P ∈ W →
        {t ∈ B | α (lowerOfIoo t) ∈ W}.Infinite := by
    intro W hW hPW
    exact hq_acc (h ⁻¹' W) (hW.preimage h.continuous) hPW
  have hP_acc_star :
      ∀ W : Set (Fin (2 * m) → DoubleArrow), IsOpen W → P ∈ W →
        {t ∈ B | Function.update (α (lowerOfIoo t)) jStar
          (α (upperOfIoo t) jStar) ∈ W}.Infinite :=
    (infinite_nhds_update_iff_infinite_nhds huv hstrict_jStar hcoord_jStar P).mpr hP_acc_minus
  have hq_acc_x :
      ∀ U : Set (OrderedTupleIntervalQuotient DoubleArrow m), IsOpen U → q ∈ U →
        ∃ t : ↥Cᶜ, t.1 ∈ B ∧ Φ t = (bStar, lStar, dirStar, qStar) ∧
          OrderedTupleIntervalQuotient.mk (xSel t) ∈ U := by
    intro U hU hqU
    have hW_open : IsOpen (h '' U) := h.isOpen_image.mpr hU
    have hPW : P ∈ h '' U := mem_image_of_mem h hqU
    obtain ⟨t, ⟨⟨htC, hΦt⟩, htW⟩⟩ := (hP_acc_star (h '' U) hW_open hPW).nonempty
    have hb : bSel ⟨t, htC⟩ = bStar := congrArg Prod.fst hΦt
    have hhx : h (OrderedTupleIntervalQuotient.mk (xSel ⟨t, htC⟩)) =
        Function.update (α (lowerOfIoo t)) jStar (α (upperOfIoo t) jStar) := by
      simpa [jStar, hb] using hhxSel ⟨t, htC⟩
    rw [← hhx] at htW
    obtain ⟨q', hq'U, hq'eq⟩ := htW
    have hmkU : OrderedTupleIntervalQuotient.mk (xSel ⟨t, htC⟩) ∈ U :=
      (h.injective hq'eq) ▸ hq'U
    exact ⟨⟨t, htC⟩, ⟨htC, hΦt⟩, hΦt, hmkU⟩
  cases dirStar
  · -- Dual case: `t < r < (xSel t lStar).coord` for all `t ∈ B`
    let Utilde := OrderedTupleIntervalQuotient.mk '' tupleSomeGeUpper m r hr₁
    let Vtilde := OrderedTupleIntervalQuotient.mk '' tupleAllLeLower m r hr₀
    have hU_open : IsOpen Utilde := (isClopen_image_tupleSomeGeUpper m r hr₁).isOpen
    have hV_open : IsOpen Vtilde := (isClopen_image_tupleAllLeLower m r hr₀).isOpen
    have hcompl : Utildeᶜ = Vtilde := compl_image_tupleSomeGeUpper m r hr₀ hr₁
    by_cases hqU : q ∈ Utilde
    · obtain ⟨t, ⟨htB, htU⟩⟩ := (hq_acc Utilde hU_open hqU).nonempty
      rcases htB with ⟨htC, hΦt⟩
      have hdir : dirSel ⟨t, htC⟩ = false := congrArg (fun z : I ↦ z.2.2.1) hΦt
      have hq_eq : qSel ⟨t, htC⟩ = qStar := congrArg (fun z : I ↦ z.2.2.2) hΦt
      have hsep := hsepSel ⟨t, htC⟩
      rw [hdir, hq_eq] at hsep
      dsimp at hsep
      have hyt_V : y t ∈ Vtilde := by
        refine ⟨OrderedTuple.const (2 * m) (lowerOfIoo t), fun _ ↦ ?_, rfl⟩
        exact DoubleArrow.le_iff.mpr (Or.inl hsep.1)
      rw [← hcompl] at hyt_V
      exact hyt_V htU
    · have hqV : q ∈ Vtilde := hcompl ▸ hqU
      obtain ⟨t, _, hΦt, hxtV⟩ := hq_acc_x Vtilde hV_open hqV
      have hl : lSel t = lStar := congrArg (fun z : I ↦ z.2.1) hΦt
      have hdir : dirSel t = false := congrArg (fun z : I ↦ z.2.2.1) hΦt
      have hq_eq : qSel t = qStar := congrArg (fun z : I ↦ z.2.2.2) hΦt
      have hsep := hsepSel t
      rw [hl, hdir, hq_eq] at hsep
      dsimp at hsep
      have hxtU : OrderedTupleIntervalQuotient.mk (xSel t) ∈ Utilde := by
        refine ⟨xSel t, ⟨lStar, ?_⟩, rfl⟩
        exact DoubleArrow.le_iff.mpr (Or.inl hsep.2)
      rw [← hcompl] at hxtV
      exact hxtV hxtU
  · -- Primary case (lines 305–330): `(xSel t lStar).coord < r < t` for all `t ∈ B`
    let Utilde := OrderedTupleIntervalQuotient.mk '' tupleSomeLeLower m r hr₀
    let Vtilde := OrderedTupleIntervalQuotient.mk '' tupleAllGeUpper m r hr₁
    have hU_open : IsOpen Utilde := (isClopen_image_tupleSomeLeLower m r hr₀).isOpen
    have hV_open : IsOpen Vtilde := (isClopen_image_tupleAllGeUpper m r hr₁).isOpen
    have hcompl : Utildeᶜ = Vtilde := compl_image_tupleSomeLeLower m r hr₀ hr₁
    by_cases hqU : q ∈ Utilde
    · obtain ⟨t, ⟨htB, htU⟩⟩ := (hq_acc Utilde hU_open hqU).nonempty
      rcases htB with ⟨htC, hΦt⟩
      have hdir : dirSel ⟨t, htC⟩ = true := congrArg (fun z : I ↦ z.2.2.1) hΦt
      have hq_eq : qSel ⟨t, htC⟩ = qStar := congrArg (fun z : I ↦ z.2.2.2) hΦt
      have hsep := hsepSel ⟨t, htC⟩
      rw [hdir, hq_eq] at hsep
      dsimp at hsep
      have hyt_V : y t ∈ Vtilde := by
        refine ⟨OrderedTuple.const (2 * m) (lowerOfIoo t), fun _ ↦ ?_, rfl⟩
        exact DoubleArrow.le_iff.mpr (Or.inl hsep.2)
      rw [← hcompl] at hyt_V
      exact hyt_V htU
    · have hqV : q ∈ Vtilde := hcompl ▸ hqU
      obtain ⟨t, _, hΦt, hxtV⟩ := hq_acc_x Vtilde hV_open hqV
      have hl : lSel t = lStar := congrArg (fun z : I ↦ z.2.1) hΦt
      have hdir : dirSel t = true := congrArg (fun z : I ↦ z.2.2.1) hΦt
      have hq_eq : qSel t = qStar := congrArg (fun z : I ↦ z.2.2.2) hΦt
      have hsep := hsepSel t
      rw [hl, hdir, hq_eq] at hsep
      dsimp at hsep
      have hxtU : OrderedTupleIntervalQuotient.mk (xSel t) ∈ Utilde := by
        refine ⟨xSel t, ⟨lStar, ?_⟩, rfl⟩
        exact DoubleArrow.le_iff.mpr (Or.inl hsep.1)
      rw [← hcompl] at hxtV
      exact hxtV hxtU

/-- For $m \ge 1$, the hyperspace $\mathcal{C}_m(\mathbb{A})$ of unions of at most $m$ non-empty
closed intervals of the double arrow space $\mathbb{A}$ is not homeomorphic to
$\mathbb{A}^{2m}$. -/
theorem not_nonempty_closedIntervalUnionHyperspace_doubleArrow_homeomorph_pi
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ Nonempty (ClosedIntervalUnionHyperspace DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow)) := by
  rintro ⟨e⟩
  exact not_nonempty_intervalQuotient_homeomorph_pi hm
    ⟨(orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow) hm).trans e⟩

/-- **Theorem 1.3 (`\label{main4}`)** (Section 1, p. 2, lines 120–122; Section 4, p. 6,
lines 288–331):
For any $m \ge 1$, the hyperspace $\mathcal{C}_m(\mathbb{A})$ of all unions of at most $m$
non-empty closed intervals of the double arrow space $\mathbb{A}$ is not topologically
homogeneous. -/
theorem not_isTopologicallyHomogeneous_closedIntervalUnionHyperspace_doubleArrow
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsTopologicallyHomogeneous (ClosedIntervalUnionHyperspace DoubleArrow m) :=
  fun hHom ↦ not_nonempty_intervalQuotient_homeomorph_pi hm
    (nonempty_intervalQuotient_homeomorph_pi_of_isTopologicallyHomogeneous_cm hm hHom)

end MainTheorem4

end Papers.arxiv_2404_13741
