module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridPairFlow

/-!
# Excluded Grid Theorem Helper: `GridPool`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridPool

variable {V α : Type*}

/-! ### Non-circular depth recurrence and flow helpers -/

section MergeParams

/-- Upper bound on `attachDepth + 1` for diameter-balanced trees of diameter at most `D`. -/
@[expose] def mergeDepthCap (D : ℕ) : ℕ :=
  BuildTree.fDiam D + 1

@[simp]
theorem mergeDepthCap_pos (D : ℕ) : 0 < mergeDepthCap D :=
  Nat.succ_pos _

/-- Per-depth anchor coefficient `10560 * (2 ^ t) ^ 2 * C₀ * mergeDepthCap D`. -/
@[expose] def mergeCoeff (t C₀ D : ℕ) : ℕ :=
  10560 * (2 ^ t) ^ 2 * C₀ * mergeDepthCap D

theorem mergeCoeff_def (t C₀ D : ℕ) :
    mergeCoeff t C₀ D = 10560 * (2 ^ t) ^ 2 * C₀ * mergeDepthCap D := rfl

/-- Non-circular depth-wise vertex count sequence `M(h)`. -/
@[expose] def mergeM (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => (h + 1) * c * (mergeM c h) ^ 3 + mergeM c h

@[simp]
theorem mergeM_zero (c : ℕ) : mergeM c 0 = 1 := rfl

theorem mergeM_pos (c : ℕ) : ∀ h : ℕ, 0 < mergeM c h
  | 0 => Nat.zero_lt_one
  | h + 1 => by
      dsimp only [mergeM]
      have := mergeM_pos c h
      omega

theorem mergeM_mono (c : ℕ) : Monotone (mergeM c) := by
  refine monotone_nat_of_le_succ fun h ↦ ?_
  dsimp only [mergeM]
  exact Nat.le_add_left _ _

theorem mergeM_step (c h : ℕ) :
    ∑ h' ∈ Finset.range (h + 1),
        mergeM c h' * (c * mergeM c h') * mergeM c (h - h') ≤
      mergeM c (h + 1) := by
  have hterm : ∀ h' ∈ Finset.range (h + 1),
      mergeM c h' * (c * mergeM c h') * mergeM c (h - h') ≤
        c * (mergeM c h) ^ 3 := by
    intro h' hh'
    have hle1 : h' ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh')
    have hle2 : h - h' ≤ h := Nat.sub_le h h'
    have hm1 : mergeM c h' ≤ mergeM c h := mergeM_mono c hle1
    have hm2 : mergeM c (h - h') ≤ mergeM c h := mergeM_mono c hle2
    have h1 : mergeM c h' * (c * mergeM c h') * mergeM c (h - h') =
        c * (mergeM c h' * mergeM c h' * mergeM c (h - h')) := by ring
    have h2 : c * (mergeM c h) ^ 3 = c * (mergeM c h * mergeM c h * mergeM c h) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left c (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hm2)
  calc ∑ h' ∈ Finset.range (h + 1),
        mergeM c h' * (c * mergeM c h') * mergeM c (h - h')
      ≤ ∑ _h' ∈ Finset.range (h + 1), c * (mergeM c h) ^ 3 := Finset.sum_le_sum hterm
    _ = (h + 1) * (c * (mergeM c h) ^ 3) := by simp
    _ = (h + 1) * c * (mergeM c h) ^ 3 := by ring
    _ ≤ (h + 1) * c * (mergeM c h) ^ 3 + mergeM c h := Nat.le_add_right _ _

/-- Upper bound `N_max` on `#t.verts` for any active tree of diameter at most `D`. -/
@[expose] def mergeNMax (t C₀ D : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (mergeDepthCap D), mergeM (mergeCoeff t C₀ D) h

theorem mergeM_le_mergeNMax {t C₀ D h : ℕ} (hh : h < mergeDepthCap D) :
    mergeM (mergeCoeff t C₀ D) h ≤ mergeNMax t C₀ D :=
  Finset.single_le_sum (f := fun j ↦ mergeM (mergeCoeff t C₀ D) j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hh)

theorem mergeNMax_pos (t C₀ D : ℕ) : 0 < mergeNMax t C₀ D :=
  (mergeM_pos (mergeCoeff t C₀ D) 0).trans_le (mergeM_le_mergeNMax (mergeDepthCap_pos D))

/-- Hop-length truncation parameter `k_max`; every step-flow walk has length `≤ 2 * k_max + 1`. -/
@[expose] def mergeKMax (t C₀ D : ℕ) : ℕ :=
  880 * 2 ^ t * mergeNMax t C₀ D * C₀

theorem nat_le_three_pow : ∀ n : ℕ, n ≤ 3 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := nat_le_three_pow n
      have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      rw [pow_succ]
      omega

theorem flowValue_filter_add_not (F : ClusterFlow α) (P : List α × ℝ → Bool) :
    flowValue (F.filter P) + flowValue (F.filter fun pw ↦ !P pw) = flowValue F := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      rw [List.filter_cons, List.filter_cons, flowValue_cons]
      cases P hd
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, flowValue_cons]
        linarith
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, flowValue_cons]
        linarith

theorem flowStartLoad_filter_le [DecidableEq α] {F : ClusterFlow α}
    (hnn : IsNonnegFlow F) (P : List α × ℝ → Bool) (u : α) :
    flowStartLoad (F.filter P) u ≤ flowStartLoad F u := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      have hhd := hnn hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hnn pw (List.mem_cons_of_mem _ hpw)
      rw [List.filter_cons, flowStartLoad_cons]
      cases P hd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnonneg : 0 ≤ if hd.1.head? = some u then hd.2 else 0 := by
          split_ifs <;> linarith
        linarith
      · simp only [↓reduceIte, flowStartLoad_cons]
        linarith

theorem flowValue_filter_pair_eq_flowPairLoad [DecidableEq α] (F : ClusterFlow α) (u v : α) :
    flowValue (F.filter fun pw ↦ decide (pw.1.head? = some u ∧ pw.1.getLast? = some v)) =
      flowPairLoad F u v := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      rw [List.filter_cons, flowPairLoad_cons]
      by_cases h : hd.1.head? = some u ∧ hd.1.getLast? = some v
      · rw [decide_eq_true h]; simp only [↓reduceIte, flowValue_cons, ih, h, and_self]
      · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte, ih, h, zero_add]

theorem exists_depth_weighted_anchor [DecidableEq α] {t : BuildTree α} {c D : ℕ}
    (hval : t.WellFormed) (hbal : t.IsDiamBalanced) (hdiam : t.diamH ≤ D)
    (hanc : ∀ s : BuildTree α, BuildTree.IsSubtree s t →
      ∀ u ∈ s.verts, s.anchorCount u ≤ c * mergeM c (s.attachDepth u))
    {f : α → ℝ} {W : ℝ} (hsum : ∑ u ∈ t.verts, f u = W) (hW : 0 ≤ W) :
    ∃ u₀ ∈ t.verts,
      W ≤ ((mergeDepthCap D : ℝ) * (mergeM c (t.attachDepth u₀) : ℝ)) * f u₀ := by
  by_contra hall
  push Not at hall
  have hne : t.verts.Nonempty := BuildTree.verts_nonempty t
  have hL : ∀ x ∈ t.verts, t.attachDepth x < mergeDepthCap D := fun x hx ↦
    Nat.lt_succ_of_le ((BuildTree.attachDepth_le_fDiam hval hbal hx).trans
      (by
        clear hall hsum
        have hfmono : ∀ a b : ℕ, a ≤ b → BuildTree.fDiam a ≤ BuildTree.fDiam b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step m _ ih =>
              change BuildTree.fDiam a ≤ (m + 1) * (BuildTree.fDiam m + 1)
              have h1 : BuildTree.fDiam m + 1 ≤ (m + 1) * (BuildTree.fDiam m + 1) :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
              omega
        exact hfmono _ _ hdiam))
  have hlt_sum :
      ∑ u ∈ t.verts, f u <
        ∑ u ∈ t.verts, W / ((mergeDepthCap D : ℝ) * (mergeM c (t.attachDepth u) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun u hu ↦ ?_
    have hpos : (0 : ℝ) < (mergeDepthCap D : ℝ) * (mergeM c (t.attachDepth u) : ℝ) := by
      exact_mod_cast Nat.mul_pos (mergeDepthCap_pos D) (mergeM_pos c (t.attachDepth u))
    exact (lt_div_iff₀' hpos).mpr (hall u hu)
  have hfib :
      ∑ u ∈ t.verts, W / ((mergeDepthCap D : ℝ) * (mergeM c (t.attachDepth u) : ℝ)) =
        ∑ h ∈ Finset.range (mergeDepthCap D),
          ∑ _u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h),
            W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := t.attachDepth)
      (fun x hx ↦ Finset.mem_range.mpr (hL x hx))]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    rw [(Finset.mem_filter.mp hu).2]
  have hle_W :
      ∑ h ∈ Finset.range (mergeDepthCap D),
          ∑ _u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h),
            W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ)) ≤ W := by
    have hterm : ∀ h ∈ Finset.range (mergeDepthCap D),
        (∑ _u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h),
          W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ))) ≤ W / (mergeDepthCap D : ℝ) := by
      intro h _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcnt : t.depthCount h ≤ mergeM c h :=
        BuildTree.depthCount_le_of_anchorBound (mergeM_zero c) (mergeM_step c) hval hanc h
      have hcnt_r : (#(t.verts.filter fun x ↦ t.attachDepth x = h) : ℝ) ≤ (mergeM c h : ℝ) := by
        exact_mod_cast hcnt
      have hm_pos : (0 : ℝ) < (mergeM c h : ℝ) := by exact_mod_cast mergeM_pos c h
      have hL_pos : (0 : ℝ) < (mergeDepthCap D : ℝ) := by exact_mod_cast mergeDepthCap_pos D
      calc (#(t.verts.filter fun x ↦ t.attachDepth x = h) : ℝ) *
              (W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ)))
          ≤ (mergeM c h : ℝ) * (W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ))) :=
            mul_le_mul_of_nonneg_right hcnt_r (div_nonneg hW (mul_pos hL_pos hm_pos).le)
        _ = W / (mergeDepthCap D : ℝ) := by
            field_simp [hm_pos.ne', hL_pos.ne']
    calc ∑ h ∈ Finset.range (mergeDepthCap D),
            ∑ _u ∈ t.verts.filter (fun x ↦ t.attachDepth x = h),
              W / ((mergeDepthCap D : ℝ) * (mergeM c h : ℝ))
        ≤ ∑ _h ∈ Finset.range (mergeDepthCap D), W / (mergeDepthCap D : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (mergeDepthCap D : ℝ) * (W / (mergeDepthCap D : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = W := by
          have hL_pos : (mergeDepthCap D : ℝ) ≠ 0 := by exact_mod_cast (mergeDepthCap_pos D).ne'
          field_simp [hL_pos]
  linarith

theorem attachDepth_merge_eq [DecidableEq α] (t₁ t₂ : BuildTree α) (u v x : α) :
    (BuildTree.merge t₁ t₂ u v).attachDepth x =
      if x ∈ t₁.verts then t₁.attachDepth x
      else t₁.attachDepth u + 1 + t₂.attachDepth x := rfl

theorem anchorCount_leaf_eq [DecidableEq α] (v u : α) :
    (BuildTree.leaf v).anchorCount u = 0 := rfl

theorem anchorCount_merge_eq [DecidableEq α] (t₁ t₂ : BuildTree α) (u₀ v₀ u : α) :
    (BuildTree.merge t₁ t₂ u₀ v₀).anchorCount u =
      t₁.anchorCount u + t₂.anchorCount u + if u = u₀ then 1 else 0 := rfl

theorem isCrossingStep_eq [DecidableEq α] (S : Finset α) (e : α × α) :
    BuildTree.isCrossingStep S e = (decide (e.1 ∈ S) != decide (e.2 ∈ S)) := rfl

theorem cutM_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset (Finset V)) : cutM H A = #(edgeCut H (A.biUnion id)) := rfl

theorem anchorCount_eq_zero_of_not_mem [DecidableEq α] :
    ∀ {t : BuildTree α} {u : α}, t.WellFormed → u ∉ t.verts → t.anchorCount u = 0
  | .leaf _, _, _, _ => rfl
  | .merge t₁ t₂ u₀ _, u, hval, hnot => by
      have h1 : u ∉ t₁.verts := fun h ↦ hnot (Finset.mem_union_left _ h)
      have h2 : u ∉ t₂.verts := fun h ↦ hnot (Finset.mem_union_right _ h)
      have hne : u ≠ u₀ := fun h ↦ h1 (h ▸ hval.2.2.2.1)
      simp only [anchorCount_merge_eq, hne, ↓reduceIte,
        anchorCount_eq_zero_of_not_mem hval.1 h1, anchorCount_eq_zero_of_not_mem hval.2.1 h2]

theorem isCrossingStep_symm [DecidableEq α] (S : Finset α) (x y : α) :
    BuildTree.isCrossingStep S (y, x) = BuildTree.isCrossingStep S (x, y) := by
  simp only [isCrossingStep_eq]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

end MergeParams

/-! ### Super-cluster merge pool state and primitive transitions -/

section SuperAccessors

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {π : Finset (Finset V)} {w : ℕ}

theorem absorbStep_tree (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).tree = sc.tree := rfl

theorem absorbStep_dom (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).dom = insert z sc.dom := rfl

theorem absorbStep_inCap (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) (y : Finset V) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).inCap y =
      if y = z then wtBetween H {z} sc.dom else sc.inCap y := rfl

theorem absorbStep_birthOut (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) (y : Finset V) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).birthOut y =
      if y = z then wtBetween H {z} (π \ insert z sc.dom) else sc.birthOut y := rfl

theorem absorbStep_phi (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) {y : Finset V} (hyz : y ≠ z) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).phi y = sc.phi y := by
  change (if y = z then _ else sc.phi y) = sc.phi y
  simp only [hyz, ↓reduceIte]

theorem absorbStep_owner (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) (y : Finset V) :
    (sc.absorbStep hpart hzπ hzD hsmall hdeg_pos h34).owner y =
      if y = z then sc.tree else sc.owner y := rfl

theorem mergePair_tree (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).tree =
      BuildTree.merge sc₁.tree sc₂.tree u₀ v₀ := rfl

theorem mergePair_dom (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).dom = sc₁.dom ∪ sc₂.dom := rfl

theorem mergePair_inCap (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) (y : Finset V) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).inCap y =
      if y ∈ sc₁.dom then sc₁.inCap y else sc₂.inCap y := rfl

theorem mergePair_birthOut (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) (y : Finset V) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).birthOut y =
      if y ∈ sc₁.dom then sc₁.birthOut y else sc₂.birthOut y := rfl

theorem mergePair_phi (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) (y : Finset V) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).phi y =
      if y ∈ sc₁.dom then sc₁.phi y else sc₂.phi y := rfl

theorem mergePair_owner (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) (y : Finset V) :
    (sc₁.mergePair sc₂ hpart hdisj hu₀ hv₀ hbal).owner y =
      if y ∈ sc₁.dom then sc₁.owner y else sc₂.owner y := rfl

end SuperAccessors

/-- Stage 3 merge pool state: a collection of pairwise-disjoint `SuperCluster`s indexed by `I`,
with frozen bridge domains, historical demands, Case-2 usage counts, recorded bridge edges,
and directed step-flows along all merge edges. -/
structure MergePool [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (π : Finset (Finset V)) (t C₀ D w : ℕ) where
  /-- Active super-cluster index keys. -/
  I : Finset (Finset V)
  /-- Active super-cluster for each key `r ∈ I`. -/
  sc : Finset V → SuperCluster H π w
  /-- Frozen neighborhood domain for Case-2 bridge clusters. -/
  frozen : Finset V → Option (Finset (Finset V))
  /-- Cumulative historical demand charged to absorbed/active clusters. -/
  histDem : Finset V → ℕ
  /-- Number of Case-2 merges that routed through cluster `x`. -/
  case2Uses : Finset V → ℕ
  /-- Set of undirected merge edges whose Case-2 step-flow routed through `x`. -/
  bridgeEdges : Finset V → Finset (Sym2 (Finset V))
  /-- Directed step-flow assigned to each oriented merge edge `(x, y)`. -/
  stepFlow : Finset V → Finset V → ClusterFlow (Finset V)
  I_ne : I.Nonempty
  dom_disj : (I : Set (Finset V)).PairwiseDisjoint fun r ↦ (sc r).dom
  clean_small : π \ I.biUnion (fun r ↦ (sc r).dom) ⊆ π.filter fun C ↦ degM H C < w
  frozen_inv : ∀ x ∈ π \ I.biUnion (fun r ↦ (sc r).dom), ∀ A₀, frozen x = some A₀ →
    A₀ ⊆ I.biUnion (fun r ↦ (sc r).dom) ∧
    (∀ C ∈ A₀, 0 < #(edgeBetween H x C)) ∧
    7 * degM H x ≤ 8 * wtBetween H {x} A₀ ∧
    case2Uses x + #(I.filter fun r ↦ ((sc r).dom ∩ A₀).Nonempty) < 16 * 2 ^ t
  unfrozen_uses : ∀ x ∈ π \ I.biUnion (fun r ↦ (sc r).dom),
    frozen x = none → case2Uses x = 0
  case2_bound : ∀ x, case2Uses x ≤ 16 * 2 ^ t - 1
  bridge_card : ∀ x, #(bridgeEdges x) ≤ case2Uses x
  psi_bound : ∀ r ∈ I, ∀ y ∈ (sc r).dom,
    histDem y +
      (∑ x ∈ π \ I.biUnion (fun r' ↦ (sc r').dom),
        (16 * 2 ^ t - case2Uses x) * #(edgeBetween H y x)) +
      wtBetween H {y} ((I.erase r).biUnion fun r' ↦ (sc r').dom)
      ≤ 16 * 2 ^ t * (sc r).birthOut y
  anc_sub : ∀ r ∈ I, ∀ s : BuildTree (Finset V), BuildTree.IsSubtree s (sc r).tree →
    ∀ u ∈ s.verts,
      s.anchorCount u ≤ mergeCoeff t C₀ D * mergeM (mergeCoeff t C₀ D) (s.attachDepth u)
  anc_charge : ∀ r ∈ I, ∀ u ∈ (sc r).tree.verts,
    ((sc r).tree.anchorCount u : ℝ) * (w : ℝ) ≤
      ((mergeDepthCap D : ℝ) *
        (mergeM (mergeCoeff t C₀ D) ((sc r).tree.attachDepth u) : ℝ) *
        (440 * (2 ^ t : ℝ))) *
      ∑ y ∈ (sc r).dom, ((histDem y : ℝ) / ((sc r).inCap y : ℝ)) *
        flowStartLoad ((sc r).phi y) u
  step_inv : ∀ r ∈ I, ∀ s₁ s₂ u₀ v₀,
    BuildTree.IsSubtree (.merge s₁ s₂ u₀ v₀) (sc r).tree →
    ∀ x y, ((x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)) →
      let F := stepFlow x y
      IsNonnegFlow F ∧
      (w : ℝ) ≤ (440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
        flowValue F ∧
      RespectsCap (clusterCap H) F ∧
      (∀ pw ∈ F,
        pw.1.head? = some x ∧
        pw.1.getLast? = some y ∧
        pw.1.Nodup ∧
        pw.1.length - 1 ≤ 2 * mergeKMax t C₀ D + 1 ∧
        (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty) ∧
        (∀ c ∈ pw.1, c = x ∨ c = y ∨
          (c ∈ π ∧ degM H c < w ∧
            (s(x, y) ∈ bridgeEdges c ∨
              (c ∈ (sc r).dom \ (sc r).tree.verts ∧
                BuildTree.IsSubtree ((sc r).owner c) (sc r).tree ∧
                BuildTree.isCrossingStep ((sc r).owner c).verts (x, y) = true)))))

namespace MergePool

section MergeLoop

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {π : Finset (Finset V)} {t C₀ D w : ℕ}

/-- Initial pool consisting of one singleton leaf `SuperCluster` per good cluster in `π`. -/
@[expose] noncomputable def init (hpart : IsClusterPartition π)
    (hgood_ne : (π.filter fun C ↦ w ≤ degM H C).Nonempty)
    (hdeg_pos : ∀ C ∈ π, 0 < degM H C) : MergePool H π t C₀ D w :=
  let π_good := π.filter fun C ↦ w ≤ degM H C
  let sc₀ : Finset V → SuperCluster H π w := fun r ↦
    if hr : r ∈ π_good then
      SuperCluster.leaf hpart (Finset.mem_filter.mp hr).1
        (Finset.mem_filter.mp hr).2 (hdeg_pos r (Finset.mem_filter.mp hr).1)
    else
      let r₀ := hgood_ne.choose
      have hr₀ := hgood_ne.choose_spec
      SuperCluster.leaf hpart (Finset.mem_filter.mp hr₀).1
        (Finset.mem_filter.mp hr₀).2 (hdeg_pos r₀ (Finset.mem_filter.mp hr₀).1)
  have hdom_eq : ∀ r ∈ π_good, (sc₀ r).dom = {r} := fun r hr ↦ by
    simp only [sc₀, hr, ↓reduceDIte]; rfl
  have htree_eq : ∀ r ∈ π_good, (sc₀ r).tree = BuildTree.leaf r := fun r hr ↦ by
    simp only [sc₀, hr, ↓reduceDIte]; rfl
  have hbo_eq : ∀ r ∈ π_good, (sc₀ r).birthOut r = degM H r := fun r hr ↦ by
    simp only [sc₀, hr, ↓reduceDIte]; rfl
  have hbi_eq : π_good.biUnion (fun r ↦ (sc₀ r).dom) = π_good := by
    ext C
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, hC⟩
      rw [hdom_eq r hr, Finset.mem_singleton] at hC
      exact hC ▸ hr
    · intro hC
      exact ⟨C, hC, by rw [hdom_eq C hC]; exact Finset.mem_singleton_self C⟩
  { I := π_good
    sc := sc₀
    frozen := fun _ ↦ none
    histDem := fun _ ↦ 0
    case2Uses := fun _ ↦ 0
    bridgeEdges := fun _ ↦ ∅
    stepFlow := fun _ _ ↦ []
    I_ne := hgood_ne
    dom_disj := fun r₁ hr₁ r₂ hr₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [hdom_eq r₁ hr₁, hdom_eq r₂ hr₂, Finset.disjoint_singleton]
      exact hne
    clean_small := by
      rw [hbi_eq]
      intro C hC
      rcases Finset.mem_sdiff.mp hC with ⟨hCπ, hCn⟩
      refine Finset.mem_filter.mpr ⟨hCπ, ?_⟩
      by_contra hge
      push Not at hge
      exact hCn (Finset.mem_filter.mpr ⟨hCπ, hge⟩)
    frozen_inv := fun _ _ _ h ↦ by simp at h
    unfrozen_uses := fun _ _ _ ↦ rfl
    case2_bound := fun _ ↦ Nat.zero_le _
    bridge_card := fun _ ↦ by simp
    psi_bound := fun r hr y hy ↦ by
      rw [hdom_eq r hr, Finset.mem_singleton] at hy
      subst y
      rw [hbo_eq r hr, hbi_eq]
      have hrπ : r ∈ π := (Finset.mem_filter.mp hr).1
      have hbi_er : (π_good.erase r).biUnion (fun r' ↦ (sc₀ r').dom) = π_good.erase r := by
        ext C
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨r', hr', hC⟩
          have hr'g := (Finset.mem_erase.mp hr').2
          rw [hdom_eq r' hr'g, Finset.mem_singleton] at hC
          exact hC ▸ hr'
        · intro hC
          have hCg := (Finset.mem_erase.mp hC).2
          exact ⟨C, hC, by rw [hdom_eq C hCg]; exact Finset.mem_singleton_self C⟩
      rw [hbi_er]
      have hsub_er : π_good.erase r ⊆ π :=
        (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
      rw [wtBetween_singleton_left H hpart hrπ hsub_er (Finset.notMem_erase r π_good)]
      have hle_wt :
          ∑ C ∈ π_good.erase r, #(edgeBetween H r C) ≤
            16 * 2 ^ t * ∑ C ∈ π_good.erase r, #(edgeBetween H r C) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have hdisj_p : Disjoint (π \ π_good) (π_good.erase r) :=
        Finset.disjoint_left.mpr fun C h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_erase.mp h2).2
      have hunion_p : (π \ π_good) ∪ (π_good.erase r) = π.erase r := by
        ext C
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        by_cases hCg : C ∈ π_good
        · have hCπ := (Finset.mem_filter.mp hCg).1
          by_cases hCr : C = r <;> simp [hCg, hCπ, hCr, hr]
        · have hne : C ≠ r := fun h ↦ hCg (h ▸ hr)
          simp [hCg, hne]
      have hdeg := degM_eq_sum_sdiff H hpart hrπ
      rw [← hunion_p, Finset.sum_union hdisj_p] at hdeg
      have hmul :
          16 * 2 ^ t * (∑ x ∈ π \ π_good, #(edgeBetween H r x)) +
            16 * 2 ^ t * (∑ C ∈ π_good.erase r, #(edgeBetween H r C)) =
          16 * 2 ^ t * degM H r := by
        rw [← mul_add, ← hdeg]
      simp only [Nat.sub_zero, ← Finset.mul_sum]
      omega
    anc_sub := fun r hr s hs u _ ↦ by
      rw [htree_eq r hr] at hs
      cases hs
      simp [anchorCount_leaf_eq]
    anc_charge := fun r hr u _ ↦ by
      rw [htree_eq r hr]
      have hnn : 0 ≤ ∑ y ∈ (sc₀ r).dom, ((0 : ℕ) : ℝ) / ((sc₀ r).inCap y : ℝ) *
          flowStartLoad ((sc₀ r).phi y) u := by simp
      simp [anchorCount_leaf_eq]
    step_inv := fun r hr s₁ s₂ u₀ v₀ hsub ↦ by
      rw [htree_eq r hr] at hsub
      cases hsub }

/-- Absorb one small cluster `z ∈ π \ I.biUnion D` into `sc r₀` (`r₀ ∈ I`). -/
@[expose] noncomputable def absorbOne (st : MergePool H π t C₀ D w) (hpart : IsClusterPartition π)
    (hdeg_pos : ∀ C ∈ π, 0 < degM H C)
    {r₀ z : Finset V} (hr₀ : r₀ ∈ st.I)
    (hz : z ∈ π \ st.I.biUnion (fun r ↦ (st.sc r).dom))
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} (st.sc r₀).dom) : MergePool H π t C₀ D w :=
  have hzπ : z ∈ π := (Finset.mem_sdiff.mp hz).1
  have hzU : z ∉ st.I.biUnion (fun r ↦ (st.sc r).dom) := (Finset.mem_sdiff.mp hz).2
  have hzD : ∀ r ∈ st.I, z ∉ (st.sc r).dom := fun r hr h ↦ hzU (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)
  have hsmall : degM H z < w := (Finset.mem_filter.mp (st.clean_small hz)).2
  let sc_new := (st.sc r₀).absorbStep hpart hzπ (hzD r₀ hr₀) hsmall (hdeg_pos z hzπ) h34
  let sc' : Finset V → SuperCluster H π w := fun r ↦ if r = r₀ then sc_new else st.sc r
  have hdom' : ∀ r, (sc' r).dom = if r = r₀ then insert z (st.sc r₀).dom else (st.sc r).dom := by
    intro r; by_cases h : r = r₀ <;> simp [sc', sc_new, h, absorbStep_dom]
  have htree' : ∀ r, (sc' r).tree = (st.sc r).tree := by
    intro r; by_cases h : r = r₀
    · subst h; simp [sc', sc_new, absorbStep_tree]
    · simp [sc', h]
  have hbi_eq : st.I.biUnion (fun r ↦ (sc' r).dom) =
      insert z (st.I.biUnion fun r ↦ (st.sc r).dom) := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ⟨r, hr, hC⟩
      rw [hdom' r] at hC
      by_cases hrr₀ : r = r₀
      · subst hrr₀; simp only [↓reduceIte, Finset.mem_insert] at hC
        rcases hC with rfl | hC0
        · exact Or.inl rfl
        · exact Or.inr ⟨r, hr, hC0⟩
      · simp only [hrr₀, ↓reduceIte] at hC
        exact Or.inr ⟨r, hr, hC⟩
    · rintro (rfl | ⟨r, hr, hC⟩)
      · exact ⟨r₀, hr₀, by rw [hdom' r₀]; simp⟩
      · refine ⟨r, hr, ?_⟩
        rw [hdom' r]
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp [hC]
        · simp [hrr₀, hC]
  have hsdiff_eq : π \ st.I.biUnion (fun r ↦ (sc' r).dom) =
      (π \ st.I.biUnion (fun r ↦ (st.sc r).dom)).erase z := by
    rw [hbi_eq]
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hsdiff_sub : π \ st.I.biUnion (fun r ↦ (sc' r).dom) ⊆
      π \ st.I.biUnion (fun r ↦ (st.sc r).dom) := by
    rw [hsdiff_eq]; exact Finset.erase_subset _ _
  { I := st.I
    sc := sc'
    frozen := st.frozen
    histDem := fun y ↦ if y = z then 0 else st.histDem y
    case2Uses := st.case2Uses
    bridgeEdges := st.bridgeEdges
    stepFlow := st.stepFlow
    I_ne := st.I_ne
    dom_disj := fun r₁ hr₁ r₂ hr₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [hdom' r₁, hdom' r₂]
      have hd := st.dom_disj hr₁ hr₂ hne
      dsimp only [Function.onFun] at hd
      by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
      · exact (hne (h1.trans h2.symm)).elim
      · subst h1; simp only [↓reduceIte, h2]
        exact Finset.disjoint_insert_left.mpr ⟨hzD r₂ hr₂, hd⟩
      · subst h2; simp only [h1, ↓reduceIte]
        exact Finset.disjoint_insert_right.mpr ⟨hzD r₁ hr₁, hd⟩
      · simp only [h1, h2, ↓reduceIte]; exact hd
    clean_small := hsdiff_sub.trans st.clean_small
    frozen_inv := fun x hx A₀ hfr ↦ by
      obtain ⟨hAsub, hApos, hA78, hAcnt⟩ := st.frozen_inv x (hsdiff_sub hx) A₀ hfr
      have hznA : z ∉ A₀ := fun h ↦ hzU (hAsub h)
      refine ⟨hAsub.trans (by rw [hbi_eq]; exact Finset.subset_insert _ _), hApos, hA78, ?_⟩
      have hfilt_eq : (st.I.filter fun r ↦ ((sc' r).dom ∩ A₀).Nonempty) =
          (st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) := by
        refine Finset.filter_congr fun r _ ↦ ?_
        rw [hdom' r]
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp only [↓reduceIte]
          have hinter : insert z (st.sc r).dom ∩ A₀ = (st.sc r).dom ∩ A₀ := by
            ext C; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ hznA (h ▸ h2)), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
          rw [hinter]
        · simp [hrr₀]
      rwa [hfilt_eq]
    unfrozen_uses := fun x hx hfr ↦ st.unfrozen_uses x (hsdiff_sub hx) hfr
    case2_bound := st.case2_bound
    bridge_card := st.bridge_card
    psi_bound := fun r hr y hy ↦ by
      have hS_old := π \ st.I.biUnion (fun r' ↦ (st.sc r').dom)
      by_cases hyz : y = z
      · subst hyz
        have hrr₀ : r = r₀ := by
          by_contra hne
          rw [hdom' r, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hy
          exact hzD r hr hy
        subst hrr₀
        have hbo : (sc' r).birthOut y = wtBetween H {y} (π \ insert y (st.sc r).dom) := by
          simp [sc', sc_new, absorbStep_birthOut]
        rw [hbo]
        simp only [↓reduceIte, zero_add]
        have hbi_er : (st.I.erase r).biUnion (fun r' ↦ (sc' r').dom) =
            (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) := by
          refine Finset.biUnion_congr rfl fun r' hr' ↦ ?_
          rw [hdom' r']
          simp [(Finset.mem_erase.mp hr').1]
        rw [hbi_er]
        have hsub1 : (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
          Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
        have hyn1 : y ∉ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) := fun h ↦
          hzU (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _) h)
        rw [wtBetween_singleton_left H hpart hzπ hsub1 hyn1,
          wtBetween_singleton_left H hpart hzπ Finset.sdiff_subset (by simp)]
        have hsum1 :
            ∑ x ∈ π \ st.I.biUnion (fun r' ↦ (sc' r').dom),
                (16 * 2 ^ t - st.case2Uses x) * #(edgeBetween H y x) ≤
              ∑ x ∈ π \ st.I.biUnion (fun r' ↦ (sc' r').dom),
                16 * 2 ^ t * #(edgeBetween H y x) :=
          Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hsum2 :
            ∑ C ∈ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom), #(edgeBetween H y C) ≤
              16 * 2 ^ t *
                ∑ C ∈ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom), #(edgeBetween H y C) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have hdisj_u : Disjoint (π \ st.I.biUnion (fun r' ↦ (sc' r').dom))
            ((st.I.erase r).biUnion fun r' ↦ (st.sc r').dom) := by
          refine Finset.disjoint_left.mpr fun C h1 h2 ↦ ?_
          have hC1 := (Finset.mem_sdiff.mp h1).2
          rw [hbi_eq] at hC1
          exact hC1 (Finset.mem_insert_of_mem
            (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _) h2))
        have hsub_u : (π \ st.I.biUnion (fun r' ↦ (sc' r').dom)) ∪
            ((st.I.erase r).biUnion fun r' ↦ (st.sc r').dom) ⊆ π \ insert y (st.sc r).dom := by
          intro C hC
          rcases Finset.mem_union.mp hC with h1 | h2
          · rcases Finset.mem_sdiff.mp h1 with ⟨hCπ, hCn⟩
            rw [hbi_eq] at hCn
            refine Finset.mem_sdiff.mpr ⟨hCπ, fun h ↦ hCn ?_⟩
            rcases Finset.mem_insert.mp h with rfl | hCD
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, hCD⟩)
          · rcases Finset.mem_biUnion.mp h2 with ⟨r', hr', hCr'⟩
            rcases Finset.mem_erase.mp hr' with ⟨hne, hr'I⟩
            refine Finset.mem_sdiff.mpr ⟨(st.sc r').dom_sub hCr', fun h ↦ ?_⟩
            rcases Finset.mem_insert.mp h with rfl | hCD
            · exact hzD r' hr'I hCr'
            · exact Finset.disjoint_left.mp (st.dom_disj hr'I hr hne) hCr' hCD
        have hsum_le :
            (∑ x ∈ π \ st.I.biUnion (fun r' ↦ (sc' r').dom), #(edgeBetween H y x)) +
              (∑ C ∈ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom), #(edgeBetween H y C)) ≤
            ∑ C ∈ π \ insert y (st.sc r).dom, #(edgeBetween H y C) := by
          rw [← Finset.sum_union hdisj_u]
          exact Finset.sum_le_sum_of_subset hsub_u
        rw [← Finset.mul_sum] at hsum1
        have hmul := Nat.mul_le_mul_left (16 * 2 ^ t) hsum_le
        rw [mul_add] at hmul
        omega
      · have hyD : y ∈ (st.sc r).dom := by
          rw [hdom' r] at hy
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simp only [↓reduceIte, Finset.mem_insert] at hy
            exact hy.resolve_left hyz
          · simpa [hrr₀] using hy
        have hbo : (sc' r).birthOut y = (st.sc r).birthOut y := by
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simp [sc', sc_new, absorbStep_birthOut, hyz]
          · simp [sc', hrr₀]
        rw [hbo, ite_eq_right_iff.mpr fun h ↦ (hyz h).elim, hsdiff_eq]
        have hsum_split :
            (∑ x ∈ (π \ st.I.biUnion (fun r' ↦ (st.sc r').dom)).erase z,
                (16 * 2 ^ t - st.case2Uses x) * #(edgeBetween H y x)) +
              (16 * 2 ^ t - st.case2Uses z) * #(edgeBetween H y z) =
            ∑ x ∈ π \ st.I.biUnion (fun r' ↦ (st.sc r').dom),
              (16 * 2 ^ t - st.case2Uses x) * #(edgeBetween H y x) :=
          Finset.sum_erase_add _ _ hz
        have hc2z : 1 ≤ 16 * 2 ^ t - st.case2Uses z := by
          have := st.case2_bound z
          have hpos : 0 < 16 * 2 ^ t := by positivity
          omega
        have hedge_le : #(edgeBetween H y z) ≤
            (16 * 2 ^ t - st.case2Uses z) * #(edgeBetween H y z) :=
          Nat.le_mul_of_pos_left _ hc2z
        have hwt_er :
            wtBetween H {y} ((st.I.erase r).biUnion fun r' ↦ (sc' r').dom) ≤
              wtBetween H {y} ((st.I.erase r).biUnion fun r' ↦ (st.sc r').dom) +
                #(edgeBetween H y z) := by
          have hyπ : y ∈ π := (st.sc r).dom_sub hyD
          have hsub_old : (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
            Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
          have hsub_new : (st.I.erase r).biUnion (fun r' ↦ (sc' r').dom) ⊆ π :=
            Finset.biUnion_subset.mpr fun r' _ ↦ (sc' r').dom_sub
          have hyn_old : y ∉ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) := by
            intro h
            rcases Finset.mem_biUnion.mp h with ⟨r', hr', hyr'⟩
            rcases Finset.mem_erase.mp hr' with ⟨hne, hr'I⟩
            exact Finset.disjoint_left.mp (st.dom_disj hr'I hr hne) hyr' hyD
          have hyn_new : y ∉ (st.I.erase r).biUnion (fun r' ↦ (sc' r').dom) := by
            intro h
            rcases Finset.mem_biUnion.mp h with ⟨r', hr', hyr'⟩
            rcases Finset.mem_erase.mp hr' with ⟨hne, hr'I⟩
            rw [hdom' r'] at hyr'
            by_cases hr'0 : r' = r₀
            · subst hr'0; simp only [↓reduceIte, Finset.mem_insert] at hyr'
              exact Finset.disjoint_left.mp (st.dom_disj hr'I hr hne)
                (hyr'.resolve_left hyz) hyD
            · simp only [hr'0, ↓reduceIte] at hyr'
              exact Finset.disjoint_left.mp (st.dom_disj hr'I hr hne) hyr' hyD
          rw [wtBetween_singleton_left H hpart hyπ hsub_new hyn_new,
            wtBetween_singleton_left H hpart hyπ hsub_old hyn_old]
          have hsub_ins : (st.I.erase r).biUnion (fun r' ↦ (sc' r').dom) ⊆
              insert z ((st.I.erase r).biUnion fun r' ↦ (st.sc r').dom) := by
            intro C hC
            rcases Finset.mem_biUnion.mp hC with ⟨r', hr', hCr'⟩
            rw [hdom' r'] at hCr'
            by_cases hr'0 : r' = r₀
            · subst hr'0; simp only [↓reduceIte, Finset.mem_insert] at hCr'
              rcases hCr' with rfl | hC0
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r', hr', hC0⟩)
            · simp only [hr'0, ↓reduceIte] at hCr'
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r', hr', hCr'⟩)
          have hzn_er : z ∉ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) := fun h ↦
            hzU (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _) h)
          calc ∑ C ∈ (st.I.erase r).biUnion (fun r' ↦ (sc' r').dom), #(edgeBetween H y C)
              ≤ ∑ C ∈ insert z ((st.I.erase r).biUnion fun r' ↦ (st.sc r').dom),
                  #(edgeBetween H y C) := Finset.sum_le_sum_of_subset hsub_ins
            _ = #(edgeBetween H y z) +
                  ∑ C ∈ (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom),
                    #(edgeBetween H y C) := Finset.sum_insert hzn_er
            _ = _ := add_comm _ _
        have hold := st.psi_bound r hr y hyD
        omega
    anc_sub := fun r hr s hs u hu ↦ by
      rw [htree' r] at hs
      exact st.anc_sub r hr s hs u hu
    anc_charge := fun r hr u hu ↦ by
      rw [htree' r] at hu ⊢
      refine (st.anc_charge r hr u hu).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub_dom : (st.sc r).dom ⊆ (sc' r).dom := by
        rw [hdom' r]
        split_ifs
        · subst_vars; exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
      have heq_on : ∑ y ∈ (st.sc r).dom,
            ((st.histDem y : ℝ) / ((st.sc r).inCap y : ℝ)) * flowStartLoad ((st.sc r).phi y) u =
          ∑ y ∈ (st.sc r).dom,
            (((if y = z then 0 else st.histDem y : ℕ) : ℝ) / ((sc' r).inCap y : ℝ)) *
              flowStartLoad ((sc' r).phi y) u := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyz : y ≠ z := fun h ↦ hzD r hr (h ▸ hy)
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp [sc', sc_new, absorbStep_inCap, absorbStep_phi, hyz]
        · simp [sc', hrr₀, hyz]
      rw [heq_on]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_dom fun y hy _ ↦ ?_
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (flowStartLoad_nonneg ((sc' r).phi_nn y hy) u)
    step_inv := fun r hr s₁ s₂ u₀ v₀ hsub x y hxy ↦ by
      rw [htree' r] at hsub
      obtain ⟨hnn, hval, hcap, hwalk⟩ := st.step_inv r hr s₁ s₂ u₀ v₀ hsub x y hxy
      refine ⟨hnn, hval, hcap, fun pw hpw ↦ ?_⟩
      obtain ⟨hhd, hlst, hnd, hlen, hedges, hint⟩ := hwalk pw hpw
      refine ⟨hhd, hlst, hnd, hlen, hedges, fun c hc ↦ ?_⟩
      rcases hint c hc with rfl | rfl | ⟨hcπ, hcsm, hbr | ⟨hcdiff, hown, hcross⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hcπ, hcsm, Or.inl hbr⟩)
      · refine Or.inr (Or.inr ⟨hcπ, hcsm, Or.inr ?_⟩)
        rcases Finset.mem_sdiff.mp hcdiff with ⟨hcD, hcnT⟩
        have hcz : c ≠ z := fun h ↦ hzD r hr (h ▸ hcD)
        have hcD' : c ∈ (sc' r).dom := by
          rw [hdom' r]
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simp [hcD]
          · simp [hrr₀, hcD]
        have hown_eq : (sc' r).owner c = (st.sc r).owner c := by
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simp [sc', sc_new, absorbStep_owner, hcz]
          · simp [sc', hrr₀]
        rw [htree' r, hown_eq]
        exact ⟨Finset.mem_sdiff.mpr ⟨hcD', hcnT⟩, hown, hcross⟩ }

/-- Exhaustively absorb all `3/4`-connected small clusters into active super-clusters,
preserving `I` and all merge trees. -/
theorem exists_absorbMax (st : MergePool H π t C₀ D w) (hpart : IsClusterPartition π)
    (hdeg_pos : ∀ C ∈ π, 0 < degM H C) :
    ∃ st' : MergePool H π t C₀ D w,
      st'.I = st.I ∧
      (∀ r ∈ st.I, (st'.sc r).tree = (st.sc r).tree) ∧
      (∀ r ∈ st.I, ∀ x ∈ π \ st'.I.biUnion (fun r' ↦ (st'.sc r').dom),
        4 * wtBetween H {x} (st'.sc r).dom < 3 * degM H x) := by
  classical
  have hrec : ∀ n : ℕ, ∀ s : MergePool H π t C₀ D w,
      #(π \ s.I.biUnion (fun r ↦ (s.sc r).dom)) = n →
      ∃ s' : MergePool H π t C₀ D w,
        s'.I = s.I ∧
        (∀ r ∈ s.I, (s'.sc r).tree = (s.sc r).tree) ∧
        (∀ r ∈ s.I, ∀ x ∈ π \ s'.I.biUnion (fun r' ↦ (s'.sc r').dom),
          4 * wtBetween H {x} (s'.sc r).dom < 3 * degM H x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s hn
        by_cases hex : ∃ r₀ ∈ s.I, ∃ z ∈ π \ s.I.biUnion (fun r ↦ (s.sc r).dom),
            3 * degM H z ≤ 4 * wtBetween H {z} (s.sc r₀).dom
        · obtain ⟨r₀, hr₀, z, hz, h34⟩ := hex
          let s₁ := s.absorbOne hpart hdeg_pos hr₀ hz h34
          have hI1 : s₁.I = s.I := rfl
          have htr1 : ∀ r ∈ s.I, (s₁.sc r).tree = (s.sc r).tree := fun r _ ↦ by
            dsimp only [s₁, absorbOne]
            by_cases h : r = r₀
            · subst h; simp [absorbStep_tree]
            · simp [h]
          have hsub_bi : s.I.biUnion (fun r ↦ (s.sc r).dom) ⊆
              s₁.I.biUnion (fun r ↦ (s₁.sc r).dom) := by
            intro C hC
            rcases Finset.mem_biUnion.mp hC with ⟨r, hr, hCr⟩
            refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
            dsimp only [s₁, absorbOne]
            by_cases h : r = r₀
            · subst h; simp [absorbStep_dom, hCr]
            · simp [h, hCr]
          have hz_in : z ∈ s₁.I.biUnion (fun r ↦ (s₁.sc r).dom) := by
            refine Finset.mem_biUnion.mpr ⟨r₀, hr₀, ?_⟩
            simp [s₁, absorbOne, absorbStep_dom]
          have hss : π \ s₁.I.biUnion (fun r ↦ (s₁.sc r).dom) ⊂
              π \ s.I.biUnion (fun r ↦ (s.sc r).dom) := by
            rw [Finset.ssubset_iff_of_subset
              (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub_bi)]
            exact ⟨z, hz, fun h ↦ (Finset.mem_sdiff.mp h).2 hz_in⟩
          have hlt : #(π \ s₁.I.biUnion (fun r ↦ (s₁.sc r).dom)) < n :=
            hn ▸ Finset.card_lt_card hss
          obtain ⟨s', hIs', htrs', h34'⟩ := ih _ hlt s₁ rfl
          exact ⟨s', hIs'.trans hI1, fun r hr ↦ (htrs' r hr).trans (htr1 r hr), h34'⟩
        · push Not at hex
          exact ⟨s, rfl, fun _ _ ↦ rfl, hex⟩
  exact hrec _ st rfl


/-- Unified oriented bridge step given an `exists_merge_bridge` output (Case 1 or Case 2):
produces an oriented pair `(r₁, r₂)` with `diamH r₂ ≤ diamH r₁`, a bridge flow `F`,
Case-2 bridge set `X`, demand increment `Δhist`, and updated `frozen'` map. -/
theorem exists_unifiedBridge (st : MergePool H π t C₀ D w)
    (ht : 1 ≤ t) (hw : 4 ≤ w) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    (hsmall_sparse : ∀ U ⊆ π.filter fun C ↦ degM H C < w,
      100 * #(internalCutEdges H U) ≤ cutM H U)
    (hI2 : 2 ≤ #st.I)
    (hcomp_bd : ∀ r ∈ st.I, ∀ K ∈ clusterComps H (st.sc r).dom, w / 2 ≤ cutM H K)
    (h34 : ∀ r ∈ st.I, ∀ x ∈ π \ st.I.biUnion (fun r' ↦ (st.sc r').dom),
      4 * wtBetween H {x} (st.sc r).dom < 3 * degM H x) :
    let d : ℕ := 2 ^ t
    let U_all : Finset (Finset V) := st.I.biUnion fun r ↦ (st.sc r).dom
    let S_clean : Finset (Finset V) := π \ U_all
    ∃ r₁ ∈ st.I, ∃ r₂ ∈ st.I, r₁ ≠ r₂ ∧
    (st.sc r₂).tree.diamH ≤ (st.sc r₁).tree.diamH ∧
    ∃ F : ClusterFlow (Finset V),
    ∃ X : Finset (Finset V), X ⊆ S_clean ∧
    ∃ Δhist : Finset V → ℕ,
    ∃ frozen' : Finset V → Option (Finset (Finset V)),
    IsNonnegFlow F ∧
    (w : ℝ) ≤ (220 * (d : ℝ)) * flowValue F ∧
    RespectsCap (clusterCap H) F ∧
    (∀ u ∈ (st.sc r₁).tree.verts, flowStartLoad F u ≤
      ∑ y ∈ (st.sc r₁).dom, ((Δhist y : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
        flowStartLoad ((st.sc r₁).phi y) u) ∧
    (∀ pw ∈ F,
      (∃ u ∈ (st.sc r₁).tree.verts, pw.1.head? = some u) ∧
      (∃ v ∈ (st.sc r₂).tree.verts, pw.1.getLast? = some v) ∧
      pw.1.Nodup ∧
      (∀ c ∈ pw.1, pw.1.head? = some c ∨ pw.1.getLast? = some c ∨ c ∈ X ∨
        (c ∈ (st.sc r₁).dom \ (st.sc r₁).tree.verts ∧
          BuildTree.IsSubtree ((st.sc r₁).owner c) (st.sc r₁).tree ∧
          ∃ u ∈ ((st.sc r₁).owner c).verts, pw.1.head? = some u) ∨
        (c ∈ (st.sc r₂).dom \ (st.sc r₂).tree.verts ∧
          BuildTree.IsSubtree ((st.sc r₂).owner c) (st.sc r₂).tree ∧
          ∃ v ∈ ((st.sc r₂).owner c).verts, pw.1.getLast? = some v)) ∧
      (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty)) ∧
    (∀ k : ℕ, (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1))
      ≤ (∑ u ∈ (st.sc r₁).tree.verts, (degM H u : ℝ)) +
        (∑ v ∈ (st.sc r₂).tree.verts, (degM H v : ℝ))) ∧
    (∀ x ∈ S_clean, ∀ A₀, frozen' x = some A₀ →
      A₀ ⊆ U_all ∧ (∀ C ∈ A₀, 0 < #(edgeBetween H x C)) ∧
      7 * degM H x ≤ 8 * wtBetween H {x} A₀ ∧
      (st.case2Uses x + if x ∈ X then 1 else 0) +
        #((st.I.erase r₂).filter fun r ↦
          ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
        < 16 * d) ∧
    (∀ x ∈ S_clean, frozen' x = none → st.case2Uses x + (if x ∈ X then 1 else 0) = 0) ∧
    (∀ x, st.case2Uses x + (if x ∈ X then 1 else 0) ≤ 16 * d - 1) ∧
    (∀ y ∈ (st.sc r₁).dom,
      Δhist y +
        (∑ x ∈ S_clean, (16 * d - (st.case2Uses x + if x ∈ X then 1 else 0)) *
          #(edgeBetween H y x)) +
        wtBetween H {y} (((st.I.erase r₂).erase r₁).biUnion fun r' ↦ (st.sc r').dom)
      ≤ (∑ x ∈ S_clean, (16 * d - st.case2Uses x) * #(edgeBetween H y x)) +
        wtBetween H {y} ((st.I.erase r₁).biUnion fun r' ↦ (st.sc r').dom)) := by
  classical
  let d : ℕ := 2 ^ t
  let U_all : Finset (Finset V) := st.I.biUnion fun r ↦ (st.sc r).dom
  let S_clean : Finset (Finset V) := π \ U_all
  have hD_ne : ∀ r ∈ st.I, (st.sc r).dom.Nonempty := fun r _ ↦
    (BuildTree.verts_nonempty (st.sc r).tree).mono (st.sc r).verts_sub
  have hfr_bridge : ∀ x ∈ S_clean, ∀ A₀, st.frozen x = some A₀ →
      A₀ ⊆ U_all ∧ 7 * degM H x ≤ 8 * wtBetween H {x} A₀ ∧
      #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) < 16 * 2 ^ t := by
    intro x hx A₀ hfr
    obtain ⟨h1, -, h3, h4⟩ := st.frozen_inv x hx A₀ hfr
    exact ⟨h1, h3, by omega⟩
  have hbridge := exists_merge_bridge ht hw hpart hfree hC_conn hsmall_sparse hI2
    (fun r _ ↦ (st.sc r).dom_sub) st.dom_disj hD_ne st.clean_small hcomp_bd h34
    st.frozen hfr_bridge
  dsimp only
  rcases hbridge with ⟨i₁, hi₁, i₂, hi₂, hne, hwt1⟩ |
      ⟨i₁, hi₁, i₂, hi₂, X, hXsub, hne, hXpr, hwt2⟩
  · -- Case 1: direct edges between `i₁` and `i₂`
    have horient : ∃ r₁ ∈ st.I, ∃ r₂ ∈ st.I, r₁ ≠ r₂ ∧
        (st.sc r₂).tree.diamH ≤ (st.sc r₁).tree.diamH ∧
        w ≤ 16 * d * wtBetween H (st.sc r₁).dom (st.sc r₂).dom := by
      by_cases hle : (st.sc i₂).tree.diamH ≤ (st.sc i₁).tree.diamH
      · exact ⟨i₁, hi₁, i₂, hi₂, hne, hle, hwt1⟩
      · refine ⟨i₂, hi₂, i₁, hi₁, hne.symm, by omega, ?_⟩
        rwa [wtBetween_symm]
    obtain ⟨r₁, hr₁, r₂, hr₂, hne12, hbal, hwt⟩ := horient
    have hdisj : Disjoint (st.sc r₁).dom (st.sc r₂).dom := st.dom_disj hr₁ hr₂ hne12
    obtain ⟨hnn, hval, hcap, hstart, hwalk, hlong⟩ :=
      bridgeFlowCase1_props hpart (st.sc r₁) (st.sc r₂) hdisj
    refine ⟨r₁, hr₁, r₂, hr₂, hne12, hbal, bridgeFlowCase1 (st.sc r₁) (st.sc r₂), ∅,
      Finset.empty_subset _, fun y ↦ wtBetween H {y} (st.sc r₂).dom, st.frozen,
      hnn, ?_, hcap, ?_, ?_, hlong, ?_, ?_, ?_, ?_⟩
    · rw [hval]
      have h1 : w ≤ 220 * d * wtBetween H (st.sc r₁).dom (st.sc r₂).dom := by
        have : 16 * d * wtBetween H (st.sc r₁).dom (st.sc r₂).dom ≤
            220 * d * wtBetween H (st.sc r₁).dom (st.sc r₂).dom :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d (by decide))
        exact hwt.trans this
      exact_mod_cast h1
    · intro u hu; rw [hstart u hu]
    · intro pw hpw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwalk pw hpw
      refine ⟨h1, h2, h3, fun c hc ↦ ?_, h5⟩
      rcases h4 c hc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · intro x hx A₀ hfr
      obtain ⟨hA1, hA2, hA3, hA4⟩ := st.frozen_inv x hx A₀ hfr
      refine ⟨hA1, hA2, hA3, ?_⟩
      simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
      -- Merging `r₂` into `r₁` cannot increase the hit count of `A₀`.
      have hle_cnt :
          #((st.I.erase r₂).filter fun r ↦
              ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
            ≤ #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) := by
        by_cases h2hit : ((st.sc r₂).dom ∩ A₀).Nonempty
        · have hsub : ((st.I.erase r₂).filter fun r ↦
              ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
            ⊆ insert r₁ ((st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty).erase r₂) := by
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨hr_er, hne_r⟩
            rcases Finset.mem_erase.mp hr_er with ⟨hn2, hrI⟩
            by_cases hr1 : r = r₁
            · subst hr1; exact Finset.mem_insert_self _ _
            · simp only [hr1, ↓reduceIte] at hne_r
              exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hn2, Finset.mem_filter.mpr ⟨hrI, hne_r⟩⟩)
          have hr2mem : r₂ ∈ st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty :=
            Finset.mem_filter.mpr ⟨hr₂, h2hit⟩
          calc _ ≤ #(insert r₁ ((st.I.filter fun r ↦
                    ((st.sc r).dom ∩ A₀).Nonempty).erase r₂)) := Finset.card_le_card hsub
            _ ≤ #((st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty).erase r₂) + 1 :=
                Finset.card_insert_le _ _
            _ = #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) :=
                Finset.card_erase_add_one hr2mem
        · refine Finset.card_le_card fun r hr ↦ ?_
          rcases Finset.mem_filter.mp hr with ⟨hr_er, hne_r⟩
          rcases Finset.mem_erase.mp hr_er with ⟨_, hrI⟩
          refine Finset.mem_filter.mpr ⟨hrI, ?_⟩
          by_cases hr1 : r = r₁
          · subst hr1; simp only [↓reduceIte, Finset.union_inter_distrib_right] at hne_r
            rcases hne_r with ⟨C, hC⟩
            rcases Finset.mem_union.mp hC with hC1 | hC2
            · exact ⟨C, hC1⟩
            · exact (h2hit ⟨C, hC2⟩).elim
          · simpa [hr1] using hne_r
      omega
    · intro x hx hfr
      simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
      exact st.unfrozen_uses x hx hfr
    · intro x; simp only [Finset.notMem_empty, ↓reduceIte, add_zero]; exact st.case2_bound x
    · intro y hy1
      simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
      have hyπ : y ∈ π := (st.sc r₁).dom_sub hy1
      have hbi_sp : (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) =
          (st.sc r₂).dom ∪ (((st.I.erase r₂).erase r₁).biUnion fun r' ↦ (st.sc r').dom) := by
        ext C
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨r', ⟨hn1, hr'I⟩, hCr'⟩
          by_cases hr'2 : r' = r₂
          · subst hr'2; exact Or.inl hCr'
          · exact Or.inr ⟨r', ⟨hn1, hr'2, hr'I⟩, hCr'⟩
        · rintro (hC2 | ⟨r', ⟨hn1, _, hr'I⟩, hCr'⟩)
          · exact ⟨r₂, ⟨hne12.symm, hr₂⟩, hC2⟩
          · exact ⟨r', ⟨hn1, hr'I⟩, hCr'⟩
      have hdisj_er : Disjoint (st.sc r₂).dom
          (((st.I.erase r₂).erase r₁).biUnion fun r' ↦ (st.sc r').dom) := by
        refine Finset.disjoint_right.mpr fun C hC hC2 ↦ ?_
        rcases Finset.mem_biUnion.mp hC with ⟨r', hr', hCr'⟩
        rcases Finset.mem_erase.mp hr' with ⟨_, hr'2⟩
        rcases Finset.mem_erase.mp hr'2 with ⟨hn2, hr'I⟩
        exact Finset.disjoint_left.mp (st.dom_disj hr₂ hr'I hn2.symm) hC2 hCr'
      have hsub1 : (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
        Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
      have hsub2 : ((st.I.erase r₂).erase r₁).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
        Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
      have hyn1 : y ∉ (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) := by
        intro h; rcases Finset.mem_biUnion.mp h with ⟨r', hr', hyr'⟩
        rcases Finset.mem_erase.mp hr' with ⟨hn1, hr'I⟩
        exact Finset.disjoint_left.mp (st.dom_disj hr'I hr₁ hn1) hyr' hy1
      have hyn2 : y ∉ (st.sc r₂).dom := Finset.disjoint_left.mp hdisj hy1
      have hyn3 : y ∉ ((st.I.erase r₂).erase r₁).biUnion (fun r' ↦ (st.sc r').dom) := fun h ↦
        hyn1 (hbi_sp.symm ▸ Finset.mem_union_right _ h)
      rw [wtBetween_singleton_left H hpart hyπ hsub1 hyn1,
        wtBetween_singleton_left H hpart hyπ (st.sc r₂).dom_sub hyn2,
        wtBetween_singleton_left H hpart hyπ hsub2 hyn3,
        hbi_sp, Finset.sum_union hdisj_er]
      omega
  · -- Case 2: bridge clusters `X ⊆ S_clean` between `i₁` and `i₂`
    have horient : ∃ r₁ ∈ st.I, ∃ r₂ ∈ st.I, r₁ ≠ r₂ ∧
        (st.sc r₂).tree.diamH ≤ (st.sc r₁).tree.diamH ∧
        (∀ x ∈ X, match st.frozen x with
          | some A₀ => ((st.sc r₁).dom ∩ A₀).Nonempty ∧ ((st.sc r₂).dom ∩ A₀).Nonempty
          | none =>
              7 * degM H x ≤ 8 * wtBetween H {x} U_all ∧
              #(st.I.filter fun r ↦ 0 < wtBetween H {x} (st.sc r).dom) < 16 * d ∧
              0 < wtBetween H {x} (st.sc r₁).dom ∧ 0 < wtBetween H {x} (st.sc r₂).dom) ∧
        w ≤ 220 * d * ∑ x ∈ X,
          min (wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₁)
            (wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₂) := by
      by_cases hle : (st.sc i₂).tree.diamH ≤ (st.sc i₁).tree.diamH
      · exact ⟨i₁, hi₁, i₂, hi₂, hne, hle, hXpr, hwt2⟩
      · refine ⟨i₂, hi₂, i₁, hi₁, hne.symm, by omega, ?_, ?_⟩
        · intro x hx
          have h := hXpr x hx
          cases hfr : st.frozen x with
          | some A₀ => simp only [hfr] at h ⊢; exact ⟨h.2, h.1⟩
          | none => simp only [hfr] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
        · simpa only [min_comm] using hwt2
    obtain ⟨r₁, hr₁, r₂, hr₂, hne12, hbal, hXpr', hwt⟩ := horient
    have hdisj : Disjoint (st.sc r₁).dom (st.sc r₂).dom := st.dom_disj hr₁ hr₂ hne12
    let A₁ : Finset V → Finset (Finset V) := fun x ↦
      match st.frozen x with | some A₀ => (st.sc r₁).dom ∩ A₀ | none => (st.sc r₁).dom
    let A₂ : Finset V → Finset (Finset V) := fun x ↦
      match st.frozen x with | some A₀ => (st.sc r₂).dom ∩ A₀ | none => (st.sc r₂).dom
    have hXπ : X ⊆ π := hXsub.trans Finset.sdiff_subset
    have hX1 : Disjoint X (st.sc r₁).dom :=
      Finset.disjoint_left.mpr fun x hx h1 ↦
        (Finset.mem_sdiff.mp (hXsub hx)).2 (Finset.mem_biUnion.mpr ⟨r₁, hr₁, h1⟩)
    have hX2 : Disjoint X (st.sc r₂).dom :=
      Finset.disjoint_left.mpr fun x hx h2 ↦
        (Finset.mem_sdiff.mp (hXsub hx)).2 (Finset.mem_biUnion.mpr ⟨r₂, hr₂, h2⟩)
    have hA₁_sub : ∀ x ∈ X, A₁ x ⊆ (st.sc r₁).dom := fun x _ ↦ by
      dsimp only [A₁]
      cases st.frozen x <;> [exact Finset.Subset.refl _; exact Finset.inter_subset_left]
    have hA₂_sub : ∀ x ∈ X, A₂ x ⊆ (st.sc r₂).dom := fun x _ ↦ by
      dsimp only [A₂]
      cases st.frozen x <;> [exact Finset.Subset.refl _; exact Finset.inter_subset_left]
    have hw1_eq : ∀ x ∈ X, wtBetween H {x} (A₁ x) =
        wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₁ := fun x _ ↦ by
      dsimp only [A₁]; cases hfr : st.frozen x with
      | none => rw [wtEff_none H hfr]
      | some A₀ => rw [wtEff_some H hfr]
    have hw2_eq : ∀ x ∈ X, wtBetween H {x} (A₂ x) =
        wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₂ := fun x _ ↦ by
      dsimp only [A₂]; cases hfr : st.frozen x with
      | none => rw [wtEff_none H hfr]
      | some A₀ => rw [wtEff_some H hfr]
    have hw1_pos : ∀ x ∈ X, 0 < wtBetween H {x} (A₁ x) := by
      intro x hx
      have hpr := hXpr' x hx
      dsimp only [A₁]
      cases hfr : st.frozen x with
      | none => simp only [hfr] at hpr; exact hpr.2.2.1
      | some A₀ =>
          simp only [hfr] at hpr
          obtain ⟨C, hC⟩ := hpr.1
          have hCpos : 0 < #(edgeBetween H x C) :=
            (st.frozen_inv x (hXsub hx) A₀ hfr).2.1 C (Finset.mem_inter.mp hC).2
          rw [wtBetween_singleton_left H hpart (hXπ hx)
            (Finset.inter_subset_left.trans (st.sc r₁).dom_sub)
            (fun h ↦ Finset.disjoint_left.mp hX1 hx (Finset.mem_inter.mp h).1)]
          exact hCpos.trans_le (Finset.single_le_sum (f := fun B ↦ #(edgeBetween H x B))
            (fun _ _ ↦ Nat.zero_le _) hC)
    have hw2_pos : ∀ x ∈ X, 0 < wtBetween H {x} (A₂ x) := by
      intro x hx
      have hpr := hXpr' x hx
      dsimp only [A₂]
      cases hfr : st.frozen x with
      | none => simp only [hfr] at hpr; exact hpr.2.2.2
      | some A₀ =>
          simp only [hfr] at hpr
          obtain ⟨C, hC⟩ := hpr.2
          have hCpos : 0 < #(edgeBetween H x C) :=
            (st.frozen_inv x (hXsub hx) A₀ hfr).2.1 C (Finset.mem_inter.mp hC).2
          rw [wtBetween_singleton_left H hpart (hXπ hx)
            (Finset.inter_subset_left.trans (st.sc r₂).dom_sub)
            (fun h ↦ Finset.disjoint_left.mp hX2 hx (Finset.mem_inter.mp h).1)]
          exact hCpos.trans_le (Finset.single_le_sum (f := fun B ↦ #(edgeBetween H x B))
            (fun _ _ ↦ Nat.zero_le _) hC)
    obtain ⟨hnn, hval, hcap, ⟨b₁, hb₁, hstart⟩, hwalk, hlong⟩ :=
      bridgeFlowCase2_props hpart (st.sc r₁) (st.sc r₂) hdisj hXπ hX1 hX2 A₁ A₂
        hA₁_sub hA₂_sub hw1_pos hw2_pos
    let frozen' : Finset V → Option (Finset (Finset V)) := fun x ↦
      if x ∈ X then
        match st.frozen x with
        | some A₀ => some A₀
        | none => some (U_all.filter fun C ↦ 0 < #(edgeBetween H x C))
      else st.frozen x
    have hcnt_drop : ∀ x ∈ S_clean, ∀ A₀,
        ((st.sc r₁).dom ∩ A₀).Nonempty → ((st.sc r₂).dom ∩ A₀).Nonempty →
        #((st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
          + 1 = #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) := by
      intro x _ A₀ h1hit h2hit
      have hfeq :
          ((st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
          = (st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty).erase r₂ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hr2 : r = r₂
        · simp [hr2]
        · by_cases hr1 : r = r₁
          · subst hr1
            have hne1 : (((st.sc r).dom ∪ (st.sc r₂).dom) ∩ A₀).Nonempty := by
              obtain ⟨C, hC⟩ := h1hit
              exact ⟨C, Finset.mem_inter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hC).1,
                  (Finset.mem_inter.mp hC).2⟩⟩
            simp [hr2, h1hit, hne1]
          · simp [hr2, hr1]
      rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hr₂, h2hit⟩)]
    have hcnt_le : ∀ A₀,
        #((st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
          ≤ #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) := by
      intro A₀
      by_cases h2hit : ((st.sc r₂).dom ∩ A₀).Nonempty
      · have hsub : ((st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
          ⊆ insert r₁ ((st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty).erase r₂) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr_er, hne_r⟩
          rcases Finset.mem_erase.mp hr_er with ⟨hn2, hrI⟩
          by_cases hr1 : r = r₁
          · subst hr1; exact Finset.mem_insert_self _ _
          · simp only [hr1, ↓reduceIte] at hne_r
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hn2, Finset.mem_filter.mpr ⟨hrI, hne_r⟩⟩)
        have hr2mem : r₂ ∈ st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty :=
          Finset.mem_filter.mpr ⟨hr₂, h2hit⟩
        calc _ ≤ #(insert r₁ ((st.I.filter fun r ↦
                  ((st.sc r).dom ∩ A₀).Nonempty).erase r₂)) := Finset.card_le_card hsub
          _ ≤ #((st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty).erase r₂) + 1 :=
              Finset.card_insert_le _ _
          _ = #(st.I.filter fun r ↦ ((st.sc r).dom ∩ A₀).Nonempty) :=
              Finset.card_erase_add_one hr2mem
      · refine Finset.card_le_card fun r hr ↦ ?_
        rcases Finset.mem_filter.mp hr with ⟨hr_er, hne_r⟩
        rcases Finset.mem_erase.mp hr_er with ⟨_, hrI⟩
        refine Finset.mem_filter.mpr ⟨hrI, ?_⟩
        by_cases hr1 : r = r₁
        · subst hr1; simp only [↓reduceIte, Finset.union_inter_distrib_right] at hne_r
          rcases hne_r with ⟨C, hC⟩
          rcases Finset.mem_union.mp hC with hC1 | hC2
          · exact ⟨C, hC1⟩
          · exact (h2hit ⟨C, hC2⟩).elim
        · simpa [hr1] using hne_r
    have hfr'_inv : ∀ x ∈ S_clean, ∀ A₀, frozen' x = some A₀ →
        A₀ ⊆ U_all ∧ (∀ C ∈ A₀, 0 < #(edgeBetween H x C)) ∧
        7 * degM H x ≤ 8 * wtBetween H {x} A₀ ∧
        (st.case2Uses x + if x ∈ X then 1 else 0) +
          #((st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty)
          < 16 * d := by
      intro x hx A₀ hfr'
      dsimp only [frozen'] at hfr'
      by_cases hxX : x ∈ X
      · simp only [hxX, ↓reduceIte] at hfr' ⊢
        have hpr := hXpr' x hxX
        cases hfr : st.frozen x with
        | some A₁' =>
            simp only [hfr, Option.some.injEq] at hfr'
            subst hfr'
            simp only [hfr] at hpr
            obtain ⟨hA1, hA2, hA3, hA4⟩ := st.frozen_inv x hx A₁' hfr
            have hdrop := hcnt_drop x hx A₁' hpr.1 hpr.2
            exact ⟨hA1, hA2, hA3, by omega⟩
        | none =>
            simp only [hfr, Option.some.injEq] at hfr'
            subst hfr'
            simp only [hfr] at hpr
            have huses0 := st.unfrozen_uses x hx hfr
            have hxπ : x ∈ π := (Finset.mem_sdiff.mp hx).1
            have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hx).2
            have hUsub : U_all ⊆ π := Finset.biUnion_subset.mpr fun r _ ↦ (st.sc r).dom_sub
            have hwt_eq : wtBetween H {x} (U_all.filter fun C ↦ 0 < #(edgeBetween H x C)) =
                wtBetween H {x} U_all := by
              rw [wtBetween_singleton_left H hpart hxπ
                  ((Finset.filter_subset _ _).trans hUsub)
                  (fun h ↦ hxnU (Finset.mem_filter.mp h).1),
                wtBetween_singleton_left H hpart hxπ hUsub hxnU]
              refine Finset.sum_subset (Finset.filter_subset _ _) fun C hCU hnot ↦ ?_
              by_contra hne0
              exact hnot (Finset.mem_filter.mpr ⟨hCU, Nat.pos_of_ne_zero hne0⟩)
            have hhit_iff : ∀ r ∈ st.I,
                ((st.sc r).dom ∩ (U_all.filter fun C ↦ 0 < #(edgeBetween H x C))).Nonempty ↔
                  0 < wtBetween H {x} (st.sc r).dom := by
              intro r hr
              rw [wtBetween_singleton_left H hpart hxπ (st.sc r).dom_sub
                (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨r, hr, h⟩))]
              constructor
              · rintro ⟨C, hC⟩
                rcases Finset.mem_inter.mp hC with ⟨hCr, hCf⟩
                exact (Finset.mem_filter.mp hCf).2.trans_le
                  (Finset.single_le_sum (f := fun B ↦ #(edgeBetween H x B))
                    (fun _ _ ↦ Nat.zero_le _) hCr)
              · intro hpos
                obtain ⟨C, hCr, hCpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
                exact ⟨C, Finset.mem_inter.mpr ⟨hCr, Finset.mem_filter.mpr
                  ⟨Finset.mem_biUnion.mpr ⟨r, hr, hCr⟩, Nat.pos_of_ne_zero hCpos⟩⟩⟩
            have h1hit := (hhit_iff r₁ hr₁).mpr hpr.2.2.1
            have h2hit := (hhit_iff r₂ hr₂).mpr hpr.2.2.2
            have hdrop := hcnt_drop x hx _ h1hit h2hit
            have hfeq : (st.I.filter fun r ↦
                ((st.sc r).dom ∩ (U_all.filter fun C ↦ 0 < #(edgeBetween H x C))).Nonempty) =
              st.I.filter fun r ↦ 0 < wtBetween H {x} (st.sc r).dom :=
              Finset.filter_congr fun r hr ↦ hhit_iff r hr
            refine ⟨Finset.filter_subset _ _, fun C hC ↦ (Finset.mem_filter.mp hC).2,
              hwt_eq.symm ▸ hpr.1, ?_⟩
            rw [hfeq] at hdrop
            omega
      · simp only [hxX, ↓reduceIte, add_zero] at hfr' ⊢
        obtain ⟨hA1, hA2, hA3, hA4⟩ := st.frozen_inv x hx A₀ hfr'
        have hle := hcnt_le A₀
        exact ⟨hA1, hA2, hA3, by omega⟩
    refine ⟨r₁, hr₁, r₂, hr₂, hne12, hbal, bridgeFlowCase2 (st.sc r₁) (st.sc r₂) X A₁ A₂,
      X, hXsub, fun y ↦ ∑ x ∈ X, #(edgeBetween H y x), frozen',
      hnn, ?_, hcap, ?_, hwalk, hlong, hfr'_inv, ?_, ?_, ?_⟩
    · rw [hval]
      have hsum_eq : ∑ x ∈ X, ((min (wtBetween H {x} (A₁ x)) (wtBetween H {x} (A₂ x)) : ℕ) : ℝ) =
          ((∑ x ∈ X, min (wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₁)
            (wtEff H st.frozen (fun r ↦ (st.sc r).dom) x r₂) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hw1_eq x hx, hw2_eq x hx]
      rw [hsum_eq]
      exact_mod_cast hwt
    · intro u hu
      rw [hstart u hu]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (flowStartLoad_nonneg ((st.sc r₁).phi_nn y hy) u)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Nat.cast_sum]
      exact (hb₁ y hy).2
    · intro x hx hfr'
      dsimp only [frozen'] at hfr'
      by_cases hxX : x ∈ X
      · simp only [hxX, ↓reduceIte] at hfr'
        cases hfr : st.frozen x <;> simp [hfr] at hfr'
      · simp only [hxX, ↓reduceIte, add_zero] at hfr' ⊢
        exact st.unfrozen_uses x hx hfr'
    · intro x
      by_cases hxX : x ∈ X
      · simp only [hxX, ↓reduceIte]
        have hfr' : ∃ A₀, frozen' x = some A₀ := by
          dsimp only [frozen']
          simp only [hxX, ↓reduceIte]
          cases st.frozen x with
          | some A₀ => exact ⟨A₀, rfl⟩
          | none => exact ⟨_, rfl⟩
        obtain ⟨A₀, hA₀⟩ := hfr'
        have hlt := (hfr'_inv x (hXsub hxX) A₀ hA₀).2.2.2
        simp only [hxX, ↓reduceIte] at hlt
        omega
      · simp only [hxX, ↓reduceIte, add_zero]
        exact st.case2_bound x
    · intro y hy1
      have hwt_le : wtBetween H {y} (((st.I.erase r₂).erase r₁).biUnion fun r' ↦ (st.sc r').dom)
          ≤ wtBetween H {y} ((st.I.erase r₁).biUnion fun r' ↦ (st.sc r').dom) := by
        have hyπ : y ∈ π := (st.sc r₁).dom_sub hy1
        have hsub1 : (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
          Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
        have hsub2 : ((st.I.erase r₂).erase r₁).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
          Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
        have hsub_er : ((st.I.erase r₂).erase r₁).biUnion (fun r' ↦ (st.sc r').dom) ⊆
            (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) := by
          refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
          intro r hr
          rcases Finset.mem_erase.mp hr with ⟨h1, h2⟩
          exact Finset.mem_erase.mpr ⟨h1, (Finset.mem_erase.mp h2).2⟩
        have hyn1 : y ∉ (st.I.erase r₁).biUnion (fun r' ↦ (st.sc r').dom) := by
          intro h; rcases Finset.mem_biUnion.mp h with ⟨r', hr', hyr'⟩
          rcases Finset.mem_erase.mp hr' with ⟨hn1, hr'I⟩
          exact Finset.disjoint_left.mp (st.dom_disj hr'I hr₁ hn1) hyr' hy1
        rw [wtBetween_singleton_left H hpart hyπ hsub2 (fun h ↦ hyn1 (hsub_er h)),
          wtBetween_singleton_left H hpart hyπ hsub1 hyn1]
        exact Finset.sum_le_sum_of_subset hsub_er
      have hsum_drop :
          (∑ x ∈ X, #(edgeBetween H y x)) +
            (∑ x ∈ S_clean, (16 * d - (st.case2Uses x + if x ∈ X then 1 else 0)) *
              #(edgeBetween H y x)) =
          ∑ x ∈ S_clean, (16 * d - st.case2Uses x) * #(edgeBetween H y x) := by
        have hXeq : ∑ x ∈ X, #(edgeBetween H y x) =
            ∑ x ∈ S_clean, (if x ∈ X then 1 else 0) * #(edgeBetween H y x) := by
          rw [← Finset.sum_subset hXsub]
          · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          · intro x _ hnot; simp [hnot]
        rw [hXeq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hxX : x ∈ X
        · have hlt : st.case2Uses x + 1 ≤ 16 * d - 1 := by
            have hfr' : ∃ A₀, frozen' x = some A₀ := by
              dsimp only [frozen']; simp only [hxX, ↓reduceIte]
              cases st.frozen x <;> exact ⟨_, rfl⟩
            obtain ⟨A₀, hA₀⟩ := hfr'
            have h := (hfr'_inv x hx A₀ hA₀).2.2.2
            simp only [hxX, ↓reduceIte] at h
            omega
          have hpos : 0 < 16 * d := by positivity
          simp only [hxX, ↓reduceIte, one_mul]
          have hsub_eq : 1 + (16 * d - (st.case2Uses x + 1)) = 16 * d - st.case2Uses x := by omega
          calc #(edgeBetween H y x) + (16 * d - (st.case2Uses x + 1)) * #(edgeBetween H y x)
              = (1 + (16 * d - (st.case2Uses x + 1))) * #(edgeBetween H y x) := by ring
            _ = (16 * d - st.case2Uses x) * #(edgeBetween H y x) := by rw [hsub_eq]
        · simp [hxX]
      dsimp only [S_clean, U_all, d] at hsum_drop ⊢
      omega

end MergeLoop

end MergePool

end GridPool

end Papers.arxiv_2407_07051.ExcludedGrid
