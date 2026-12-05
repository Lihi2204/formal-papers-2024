module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Foda--Manabe Label, Coordinate, and Dynamical Symbol Transitions

Top-layer coordinate and color-counting bounds, Case A, Case B, initial-condition, and
empty-top-layer transitions for Foda--Manabe labels, induced label tuples, merged sequences,
dynamical counting symbols $C^{(p)}(r, l)$, and shifted dynamical parameters $\lambda^{[p]}$,
together with the zero-offset specialization to standard elliptic weight functions.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2412_13561

section PrivateHelpers
variable {m m' : ℕ} {k : Fin (m + 1) → ℕ} {k' : Fin (m' + 1) → ℕ} {L_I L_II : Fin m → ℕ}
  {L_top L_top' : ℕ} {I : Fin (m + 1) → Finset ℕ} {L_I' L_II' : Fin m' → ℕ}
  {J : Fin (m' + 1) → Finset ℕ}
private theorem strictMonoOn_injOn {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x < y → f x < f y) : Set.InjOn f S := fun _ hx _ hy h ↦
  (lt_trichotomy _ _).elim (fun h1 ↦ absurd h (hf hx hy h1).ne) fun h1 ↦
    h1.elim id fun h1 ↦ absurd h.symm (hf hy hx h1).ne
private theorem rankInSet_image_of_strictMonoOn {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x < y → f x < f y) {x : ℕ} (hx : x ∈ S) :
    rankInSet (S.image f) (f x) = rankInSet S x := by
  rw [rankInSet_def, rankInSet_def]
  have h : (S.image f).filter (· ≤ f x) = (S.filter (· ≤ x)).image f := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨z, hz, hzy⟩, hy⟩ ↦ ⟨z, ⟨hz, not_lt.mp fun h1 ↦ ?_⟩, hzy⟩, fun ⟨z, ⟨hz, hzx⟩,
        hzy⟩ ↦ ⟨⟨z, hz, hzy⟩, (eq_or_lt_of_le hzx).elim (fun h1 ↦ by rw [← hzy, h1])
          fun h1 ↦ hzy ▸ (hf hz hx h1).le⟩⟩
    have := hf hx hz h1; omega
  rw [h, Finset.card_image_of_injOn ((strictMonoOn_injOn hf).mono (Finset.filter_subset _ _))]
private theorem sortedElem_sdiff_max {S : Finset ℕ} {k' x : ℕ} (hc : S.card = k' + 1)
    (hx : x ∈ S) (hmax : ∀ y ∈ S, y ≤ x) {a : ℕ} (ha : a < k') :
    sortedElem (S \ {x}) a = sortedElem S a := by
  have hc' : (S \ {x}).card = k' := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton, hc]
    omega
  let e : Fin k' ↪o ℕ := OrderEmbedding.ofStrictMono (fun i ↦ S.orderEmbOfFin hc i.castSucc)
    fun _ _ h ↦ (S.orderEmbOfFin hc).strictMono h
  have hm : ∀ i : Fin k', e i ∈ S \ {x} := fun i ↦ Finset.mem_sdiff.mpr
    ⟨Finset.orderEmbOfFin_mem S hc i.castSucc, fun h ↦ by
      rw [Finset.mem_singleton] at h
      have h1 := (S.orderEmbOfFin hc).strictMono (Fin.castSucc_lt_last i)
      have h2 := hmax _ (Finset.orderEmbOfFin_mem S hc (Fin.last k'))
      change S.orderEmbOfFin hc i.castSucc = x at h; omega⟩
  rw [sortedElem_eq_orderEmbOfFin hc' ⟨a, ha⟩, ← congrFun (Finset.orderEmbOfFin_unique hc' hm
    e.strictMono) ⟨a, ha⟩, sortedElem_eq_orderEmbOfFin hc ⟨a, by omega⟩]; rfl
private theorem topRight_mem_hatI (L_I L_II : Fin m → ℕ) (hL : 1 ≤ L_top) :
    topRightCoord L_I L_top ∈ hatI L_I L_II L_top (Fin.last m) := by
  rw [hatI_last, Finset.mem_Icc, leftOffset_last, topRightCoord_def]; omega
private theorem mem_Icc_of_mem_hatI {p : Fin (m + 1)} {r : ℕ} (hr : r ∈ hatI L_I L_II L_top p) :
    r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
  simpa [hatI_zero] using hatI_anti L_I L_II L_top (Fin.zero_le p) hr
private theorem coordLayer_last_of_mem {r : ℕ} (hr : r ∈ hatI L_I L_II L_top (Fin.last m)) :
    coordLayer L_I L_II L_top r = Fin.last m := (coordLayer_eq_iff (mem_Icc_of_mem_hatI hr) _).mpr
  ⟨hr, fun q hq ↦ absurd hq.symm (Fin.castSucc_lt_last q).ne⟩
private theorem rankInSet_Icc_add {lo hi r : ℕ} (hr : r ∈ Finset.Icc (lo + 1) hi) :
    lo + rankInSet (Finset.Icc (lo + 1) hi) r = r := by
  rw [Finset.mem_Icc] at hr; rw [rankInSet_def]
  have h : (Finset.Icc (lo + 1) hi).filter (· ≤ r) = Finset.Icc (lo + 1) r := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [h, Nat.card_Icc]; omega
private theorem image_inj_mem {S : Finset ℕ} {f : ℕ → ℕ} {r : ℕ}
    (h1 : ∀ ⦃x⦄, x ∈ S → x < r → f x < f r) (h2 : ∀ ⦃x⦄, x ∈ S → r < x → f r < f x) :
    f r ∈ S.image f ↔ r ∈ S := ⟨fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨y, hy, hyr⟩
    exact (lt_trichotomy y r).elim (fun lt ↦ absurd hyr (h1 hy lt).ne) fun c ↦
      c.elim (· ▸ hy) fun gt ↦ absurd hyr.symm (h2 hy gt).ne, fun h ↦ Finset.mem_image_of_mem _ h⟩
private theorem inducedSet_eq_of_image (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin m)
    (q' : Fin m') (f : ℕ → ℕ) (hJ : J q'.castSucc = (I q.castSucc).image f)
    (hact : activeCoords L_I' L_II' L_top' J q' = (activeCoords L_I L_II L_top I q).image f)
    (hsm : ∀ ⦃x⦄, x ∈ activeCoords L_I L_II L_top I q → ∀ ⦃y⦄,
      y ∈ activeCoords L_I L_II L_top I q → x < y → f x < f y) :
    inducedSet L_I' L_II' L_top' J q' = inducedSet L_I L_II L_top I q := by
  rw [inducedSet_def, inducedSet_def, hJ, hact]; ext s; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hs⟩ ↦ ⟨r, hr, (rankInSet_image_of_strictMonoOn hsm
      (subset_activeCoords hI q hr)).symm.trans hs⟩,
    fun ⟨r, hr, hs⟩ ↦ ⟨f r, ⟨r, hr, rfl⟩, (rankInSet_image_of_strictMonoOn hsm
      (subset_activeCoords hI q hr)).trans hs⟩⟩
private theorem activeCoords_image_of_sub (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (hJ : IsFodaManabeLabel k' L_I' L_II' L_top' J) (q : Fin m) (q' : Fin m') (f : ℕ → ℕ)
    (hinj : Set.InjOn f (activeCoords L_I L_II L_top I q))
    (hcard : L_I' q' + k' q'.succ + L_II' q' ≤ L_I q + k q.succ + L_II q)
    (h1 : ∀ r ∈ hatI L_I L_II L_top q.castSucc \ hatI L_I L_II L_top q.succ,
      f r ∈ hatI L_I' L_II' L_top' q'.castSucc ∧ f r ∉ hatI L_I' L_II' L_top' q'.succ)
    (h2 : J q'.succ = (I q.succ).image f) :
    activeCoords L_I' L_II' L_top' J q' = (activeCoords L_I L_II L_top I q).image f := by
  refine (Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_).symm
  · rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff] at hr ⊢
    exact hr.elim (fun h ↦ Or.inl (h1 r (Finset.mem_sdiff.mpr h)))
      fun h ↦ Or.inr (h2 ▸ Finset.mem_image_of_mem _ h)
  · rw [Finset.card_image_of_injOn hinj, card_activeCoords hI, card_activeCoords hJ]; exact hcard
private theorem colorOfLabel_reduce_of_not_mem_top {L_I L_II : Fin (m' + 1) → ℕ}
    {I : Fin (m' + 2) → Finset ℕ} {r s : ℕ} (hni : r ∉ hatI L_I L_II L_top (Fin.last (m' + 1)))
    (hhat : ∀ a : Fin m',
      s ∈ hatI L_I' L_II' L_top' a.succ ↔ r ∈ hatI L_I L_II L_top a.succ.castSucc)
    (hI_iff : ∀ p : Fin (m' + 1), s ∈ J p ↔ r ∈ I p.castSucc) :
    (colorOfLabel L_I' L_II' L_top' J s).castSucc = colorOfLabel L_I L_II L_top I r := by
  have hne : coordLayer L_I L_II L_top r ≠ Fin.last (m' + 1) := fun h ↦
    hni (Fin.succ_last m' ▸ mem_hatI_succ_iff_le_coordLayer.mpr (h ▸ le_rfl))
  have hlay : (coordLayer L_I' L_II' L_top' s).castSucc = coordLayer L_I L_II L_top r := by
    ext; rw [Fin.val_castSucc, coordLayer_def, coordLayer_def, Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_castSucc (n := m')]
    simp only [Fin.succ_last, Fin.succ_castSucc, hni, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [hhat a]
  ext; rw [Fin.val_castSucc, colorOfLabel_def, colorOfLabel_def, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_castSucc (n := m' + 1)]
  have hnl : ¬ Fin.last (m' + 1) ≤ (coordLayer L_I' L_II' L_top' s).castSucc :=
    not_le_of_gt (Fin.castSucc_lt_last _)
  simp [← hlay, hnl, Fin.castSucc_le_castSucc_iff, hI_iff]
private theorem colorCount_image_bij {col : ℕ → Fin (m + 2)} {col' : ℕ → Fin (m' + 2)}
    (p : Fin (m + 1)) (p' : Fin (m' + 1)) (r : ℕ) (l : Fin (m + 2)) (l' : Fin (m' + 2))
    (f g : ℕ → ℕ) (hfg : ∀ s, f (g s) = s)
    (hgf : ∀ j ∈ hatI L_I L_II L_top p, j ≤ r → col j = l → g (f j) = j)
    (hiff : ∀ s, (s ∈ hatI L_I' L_II' L_top' p' ∧ s ≤ f r ∧ col' s = l') ↔
      (g s ∈ hatI L_I L_II L_top p ∧ g s ≤ r ∧ col (g s) = l)) :
    colorCount L_I' L_II' L_top' col' p' (f r) l' = colorCount L_I L_II L_top col p r l := by
  have hf : ((hatI L_I L_II L_top p).filter fun j ↦ j ≤ r ∧ col j = l) =
      ((hatI L_I' L_II' L_top' p').filter fun s ↦ s ≤ f r ∧ col' s = l').image g := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨f j, (hiff (f j)).mpr (by rw [hgf j h1 h2 h3]; exact ⟨h1, h2, h3⟩),
        hgf j h1 h2 h3⟩, fun ⟨s, hs, h⟩ ↦ h ▸ (hiff s).mp hs⟩
  rw [colorCount_def, colorCount_def, hf, Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
    simpa [hfg] using congrArg f h]
private theorem elemI_reduce_last_of_rank_eq {k : Fin (m' + 2) → ℕ} {L_I L_II : Fin (m' + 1) → ℕ}
    {I : Fin (m' + 2) → Finset ℕ} (hI : IsFodaManabeLabel k L_I L_II L_top I) (f : ℕ → ℕ)
    (hJ : J (Fin.last m') = (I (Fin.last m').castSucc).image f) (lo : ℕ)
    (hrk : ∀ r ∈ I (Fin.last m').castSucc,
      lo + rankInSet (activeCoords L_I L_II L_top I (Fin.last m')) r = f r)
    {a b : Fin (k (Fin.last m').castSucc)} (hab : a.1 = b.1) :
    elemI (k := fun p : Fin (m' + 1) ↦ k p.castSucc) J (Fin.last m') a =
      lo + elemTildeI L_I L_II L_top I (Fin.last m') b := by
  have hs : J (Fin.last m') = (inducedSet L_I L_II L_top I (Fin.last m')).image (lo + ·) := by
    rw [hJ, inducedSet_def]; ext s; simp only [Finset.mem_image]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨rankInSet _ r, ⟨r, hr, rfl⟩, h ▸ hrk r hr⟩,
      fun ⟨_, ⟨r, hr, rfl⟩, h⟩ ↦ ⟨r, hr, (hrk r hr).symm.trans h⟩⟩
  rw [elemI_def, elemTildeI_def, hs, hab]
  exact sortedElem_image_of_strictMonoOn (card_inducedSet hI (Fin.last m'))
    (fun _ _ _ _ h ↦ Nat.add_lt_add_left h lo) b
private theorem isFodaManabeLabel_of_image (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (idx : Fin (m' + 1) → Fin (m + 1)) (idxQ : Fin m' → Fin m) (f : ℕ → ℕ)
    (hS : ∀ q : Fin m', idx q.succ = (idxQ q).succ)
    (hC : ∀ q : Fin m', idx q.castSucc = (idxQ q).castSucc) (hJ : ∀ p, J p = (I (idx p)).image f)
    (hk : ∀ p, k' p = k (idx p)) (hinj : ∀ p, Set.InjOn f (I (idx p)))
    (hhat : ∀ p, ∀ r ∈ I (idx p), f r ∈ hatI L_I' L_II' L_top' p ↔ r ∈ hatI L_I L_II L_top (idx p))
    (hhatS : ∀ q : Fin m', ∀ r ∈ I (idx q.castSucc),
      f r ∈ hatI L_I' L_II' L_top' q.succ ↔ r ∈ hatI L_I L_II L_top (idx q.succ)) :
    IsFodaManabeLabel k' L_I' L_II' L_top' J := by
  rw [isFodaManabeLabel_iff]; refine ⟨fun p s hs ↦ ?_, fun p ↦ ?_, fun q s hs ↦ ?_⟩
  · rcases Finset.mem_image.mp (hJ p ▸ hs) with ⟨r, hr, rfl⟩
    exact (hhat p r hr).mpr (hI.subset_hatI (idx p) hr)
  · rw [hJ p, hk p, Finset.card_image_of_injOn (hinj p), hI.card_eq]
  · rw [Finset.mem_inter, hJ q.castSucc] at hs; rcases Finset.mem_image.mp hs.1 with ⟨r, hr, rfl⟩
    rw [hJ q.succ]; refine Finset.mem_image_of_mem _ (hS q ▸ hI.inter_subset (idxQ q) ?_)
    exact Finset.mem_inter.mpr ⟨hC q ▸ hr, hS q ▸ (hhatS q r hr).mp hs.2⟩
end PrivateHelpers

/-! ### 1. Top-layer coordinate bounds and color-counting identities -/

section TopLayerBounds
variable {m : ℕ} {k : Fin (m + 1) → ℕ} {L_I L_II : Fin m → ℕ} {L_top : ℕ}
  {I : Fin (m + 1) → Finset ℕ} (hI : IsFodaManabeLabel k L_I L_II L_top I)
include hI
theorem k_last_le : k (Fin.last m) ≤ L_top := by
  rw [← hI.card_eq _, ← card_hatI_last L_I L_II L_top]; exact Finset.card_le_card (hI.subset_hatI _)
theorem k_castSucc_le (q : Fin m) : k q.castSucc ≤ L_I q + k q.succ + L_II q := by
  rw [← hI.card_eq _, ← card_activeCoords hI q]
  exact Finset.card_le_card (subset_activeCoords hI q)
theorem k_le_card_active : k (Fin.last m) ≤ L_top ∧
    ∀ q : Fin m, k q.castSucc ≤ L_I q + k q.succ + L_II q := ⟨k_last_le hI, k_castSucc_le hI⟩
theorem eq_empty_of_L_top_zero (hL : L_top = 0) : I (Fin.last m) = ∅ ∧ k (Fin.last m) = 0 := by
  have hk : k (Fin.last m) = 0 := by have := k_last_le hI; omega
  exact ⟨Finset.card_eq_zero.mp ((hI.card_eq _).trans hk), hk⟩
theorem elemI_last_mem_hatI (a : Fin (k (Fin.last m))) : leftOffset L_I (Fin.last m) + 1 ≤
    elemI I (Fin.last m) a ∧ elemI I (Fin.last m) a ≤ topRightCoord L_I L_top := by
  simpa [hatI_last, Finset.mem_Icc] using hI.subset_hatI _ (elemI_mem hI (Fin.last m) a)
theorem k_last_pos_of_mem (hmem : topRightCoord L_I L_top ∈ I (Fin.last m)) : 1 ≤ k (Fin.last m) :=
  hI.card_eq _ ▸ Finset.card_pos.mpr ⟨_, hmem⟩
theorem elemI_last_eq_topRightCoord (hmem : topRightCoord L_I L_top ∈ I (Fin.last m))
    {a : Fin (k (Fin.last m))} (ha : a.1 + 1 = k (Fin.last m)) :
    elemI I (Fin.last m) a = topRightCoord L_I L_top := by
  rcases Finset.mem_image.mp ((image_elemI hI (Fin.last m)).symm ▸ hmem) with ⟨b, _, hb⟩
  have hba : b = a := by_contra fun hne ↦ by
    have := elemI_strictMono hI (Fin.last m) (show b < a from Fin.lt_def.mpr
      (by have : b.1 ≠ a.1 := fun hv ↦ hne (Fin.ext hv); omega))
    have := (elemI_last_mem_hatI hI a).2; omega
  rw [← hba, hb]
theorem elemI_last_eq_topRightCoord_of_succ (hmem : topRightCoord L_I L_top ∈ I (Fin.last m))
    {k' : ℕ} (hk : k (Fin.last m) = k' + 1) : elemI I (Fin.last m)
      ⟨k', Nat.lt_of_lt_of_eq (Nat.lt_succ_self k') hk.symm⟩ = topRightCoord L_I L_top :=
  elemI_last_eq_topRightCoord hI hmem (by simp [hk])
theorem elemI_last_lt_topRightCoord_of_mem (hmem : topRightCoord L_I L_top ∈ I (Fin.last m))
    {a : Fin (k (Fin.last m))} (ha : a.1 + 1 < k (Fin.last m)) :
    elemI I (Fin.last m) a < topRightCoord L_I L_top :=
  (elemI_strictMono hI _ (Fin.lt_def.mpr (show a.1 < k (Fin.last m) - 1 by omega))).trans_eq
    (elemI_last_eq_topRightCoord hI hmem (a := ⟨k (Fin.last m) - 1, by omega⟩) (by simp; omega))
theorem lt_topRightCoord_of_mem_I_last (hnot : topRightCoord L_I L_top ∉ I (Fin.last m))
    {r : ℕ} (hr : r ∈ I (Fin.last m)) : r < topRightCoord L_I L_top :=
  lt_of_le_of_ne ((hatI_last _ _ _ ▸ Finset.mem_Icc.mp) (hI.subset_hatI _ hr)).2 fun h ↦
    hnot (h ▸ hr)
theorem k_last_le_pred_of_not_mem (hL : 1 ≤ L_top)
    (hnot : topRightCoord L_I L_top ∉ I (Fin.last m)) : k (Fin.last m) ≤ L_top - 1 := by
  have hs : I (Fin.last m) ⊆ (hatI L_I L_II L_top (Fin.last m)).erase (topRightCoord L_I L_top) :=
    fun r hr ↦ Finset.mem_erase.mpr
      ⟨(lt_topRightCoord_of_mem_I_last hI hnot hr).ne, hI.subset_hatI _ hr⟩
  rw [← hI.card_eq _, ← card_hatI_last L_I L_II L_top,
    ← Finset.card_erase_of_mem (topRight_mem_hatI L_I L_II hL)]
  exact Finset.card_le_card hs
theorem colorOfLabel_top_eq_last_iff {r : ℕ} (hr : r ∈ hatI L_I L_II L_top (Fin.last m)) :
    colorOfLabel L_I L_II L_top I r = Fin.last (m + 1) ↔ r ∉ I (Fin.last m) := by
  have hr0 := mem_Icc_of_mem_hatI hr
  have hle := colorOfLabel_le_iff_mem hI hr0 ((mem_hatI_iff_le_coordLayer hr0 _).mp hr)
  have := (colorOfLabel L_I L_II L_top I r).2; rw [Fin.ext_iff, Fin.val_last] at *
  exact ⟨fun h hm ↦ by have := hle.mpr hm; omega, fun h ↦ by_contra fun hn ↦ h (hle.mp (by omega))⟩
/-- Top-layer count of color $M + 1$ up to $L^{\mathrm{I}}$ equals $L_M - k_M$. -/
theorem colorCount_last_topRightCoord_last : colorCount L_I L_II L_top
    (colorOfLabel L_I L_II L_top I) (Fin.last m) (topRightCoord L_I L_top) (Fin.last (m + 1)) =
      L_top - k (Fin.last m) := by
  rw [colorCount_def]
  have hf : (hatI L_I L_II L_top (Fin.last m)).filter (fun j ↦ j ≤ topRightCoord L_I L_top ∧
      colorOfLabel L_I L_II L_top I j = Fin.last (m + 1)) =
      hatI L_I L_II L_top (Fin.last m) \ I (Fin.last m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨hj, _, hc⟩ ↦ ⟨hj, (colorOfLabel_top_eq_last_iff hI hj).mp hc⟩, fun ⟨hj, hn⟩ ↦
      ⟨hj, ((hatI_last _ _ _ ▸ Finset.mem_Icc.mp) hj).2,
        (colorOfLabel_top_eq_last_iff hI hj).mpr hn⟩⟩
  rw [hf, Finset.card_sdiff_of_subset (hI.subset_hatI _), card_hatI_last, hI.card_eq]
theorem I_last_eq_singleton_of_k_one (hk : k (Fin.last m) = 1)
    (hmem : topRightCoord L_I L_top ∈ I (Fin.last m)) :
    I (Fin.last m) = {topRightCoord L_I L_top} := by
  rcases Finset.card_eq_one.mp ((hI.card_eq _).trans hk) with ⟨x, hx⟩
  rw [hx, Finset.mem_singleton] at hmem; rw [hx, hmem]
theorem colorOfLabel_topSiteCoord_eq_last_of_k_one (hk : k (Fin.last m) = 1)
    (hmem : topRightCoord L_I L_top ∈ I (Fin.last m)) {j : Fin L_top} (hj : j.1 < L_top - 1) :
    colorOfLabel L_I L_II L_top I (topSiteCoord L_I j) = Fin.last (m + 1) := by
  have hm : topSiteCoord L_I j ∈ hatI L_I L_II L_top (Fin.last m) := by
    rw [hatI_last, Finset.mem_Icc, topSiteCoord_def, leftOffset_last, topRightCoord_def]; omega
  rw [colorOfLabel_top_eq_last_iff hI hm, I_last_eq_singleton_of_k_one hI hk hmem,
    Finset.mem_singleton, topSiteCoord_def, leftOffset_last, topRightCoord_def]; omega
theorem colorCount_last_topRightCoord_self_of_k_one (hL : 1 ≤ L_top) (hk : k (Fin.last m) = 1)
    (hmem : topRightCoord L_I L_top ∈ I (Fin.last m)) :
    colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) (Fin.last m)
      (topRightCoord L_I L_top) (colorOfLabel L_I L_II L_top I (topRightCoord L_I L_top)) = 1 := by
  rw [colorCount_def]
  have hne := (colorOfLabel_topRightCoord_eq_last_iff hL hI).not.mpr (not_not.mpr hmem)
  have hf : (hatI L_I L_II L_top (Fin.last m)).filter (fun j ↦ j ≤ topRightCoord L_I L_top ∧
      colorOfLabel L_I L_II L_top I j = colorOfLabel L_I L_II L_top I
        (topRightCoord L_I L_top)) = {topRightCoord L_I L_top} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hj, _, hc⟩ ↦ by_contra fun h ↦ hne (hc.symm.trans ?_),
      fun h ↦ by subst h; exact ⟨topRight_mem_hatI L_I L_II hL, le_rfl, rfl⟩⟩
    rw [colorOfLabel_top_eq_last_iff hI hj, I_last_eq_singleton_of_k_one hI hk hmem,
      Finset.mem_singleton]; exact h
  rw [hf, Finset.card_singleton]
end TopLayerBounds

/-! ### 2. Case A label transitions (multi-layer and single-layer) -/

section CaseATransition
section MultiLayer
variable {m' : ℕ}
/-- Reduced multiplicity tuple after Case A specialization in layer $M$. -/
def caseAK (k : Fin (m' + 2) → ℕ) : Fin (m' + 2) → ℕ :=
  Function.update k (Fin.last (m' + 1)) (k (Fin.last (m' + 1)) - 1)
theorem caseAK_def (k : Fin (m' + 2) → ℕ) :
    caseAK k = Function.update k (Fin.last (m' + 1)) (k (Fin.last (m' + 1)) - 1) := by rfl
@[simp, grind =] theorem caseAK_last (k : Fin (m' + 2) → ℕ) :
    caseAK k (Fin.last (m' + 1)) = k (Fin.last (m' + 1)) - 1 := by simp [caseAK_def]
@[simp, grind =] theorem caseAK_castSucc (k : Fin (m' + 2) → ℕ) (q : Fin (m' + 1)) :
    caseAK k q.castSucc = k q.castSucc := by
  rw [caseAK_def, Function.update_of_ne (Fin.castSucc_lt_last q).ne]
/-- Augmented right-site counts after moving the frozen spectral variable into layer $M - 1$. -/
def caseAL_II (L_II : Fin (m' + 1) → ℕ) : Fin (m' + 1) → ℕ :=
  Function.update L_II (Fin.last m') (L_II (Fin.last m') + 1)
theorem caseAL_II_def (L_II : Fin (m' + 1) → ℕ) :
    caseAL_II L_II = Function.update L_II (Fin.last m') (L_II (Fin.last m') + 1) := by rfl
@[simp, grind =] theorem caseAL_II_last (L_II : Fin (m' + 1) → ℕ) :
    caseAL_II L_II (Fin.last m') = L_II (Fin.last m') + 1 := by simp [caseAL_II_def]
@[simp, grind =] theorem caseAL_II_of_ne (L_II : Fin (m' + 1) → ℕ) {q : Fin (m' + 1)}
    (hq : q ≠ Fin.last m') : caseAL_II L_II q = L_II q := by
  rw [caseAL_II_def, Function.update_of_ne hq]
/-- Foda--Manabe label tuple obtained in Case A by deleting $L^{\mathrm{I}}$ from layer $M$. -/
def caseALabel (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (p : Fin (m' + 2)) : Finset ℕ :=
  if p = Fin.last (m' + 1) then I p \ {topRightCoord L_I L_top} else I p
theorem caseALabel_def (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (p : Fin (m' + 2)) : caseALabel L_I L_top I p =
      if p = Fin.last (m' + 1) then I p \ {topRightCoord L_I L_top} else I p := by rfl
@[simp, grind =] theorem caseALabel_last (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ)
    (I : Fin (m' + 2) → Finset ℕ) : caseALabel L_I L_top I (Fin.last (m' + 1)) =
      I (Fin.last (m' + 1)) \ {topRightCoord L_I L_top} := by simp [caseALabel_def]
@[simp, grind =] theorem caseALabel_castSucc (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ)
    (I : Fin (m' + 2) → Finset ℕ) (q : Fin (m' + 1)) :
    caseALabel L_I L_top I q.castSucc = I q.castSucc := by
  simp [caseALabel_def, (Fin.castSucc_lt_last q).ne]

section
variable {k : Fin (m' + 2) → ℕ} (L_I L_II : Fin (m' + 1) → ℕ) {L_top : ℕ}
  (I : Fin (m' + 2) → Finset ℕ)
theorem totalCoords_caseALabel (hL : 1 ≤ L_top) :
    totalCoords L_I (caseAL_II L_II) (L_top - 1) = totalCoords L_I L_II L_top := by
  rw [totalCoords_def, totalCoords_def, Fin.sum_univ_castSucc (f := caseAL_II L_II),
    Fin.sum_univ_castSucc (f := L_II), caseAL_II_last]
  have hs : (∑ i : Fin m', caseAL_II L_II i.castSucc) = ∑ i : Fin m', L_II i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ caseAL_II_of_ne L_II (Fin.castSucc_lt_last i).ne
  rw [hs]; omega
theorem hatI_caseALabel_castSucc (hL : 1 ≤ L_top) (q : Fin (m' + 1)) :
    hatI L_I (caseAL_II L_II) (L_top - 1) q.castSucc = hatI L_I L_II L_top q.castSucc := by
  rw [hatI_def, hatI_def, totalCoords_caseALabel L_I L_II hL, rightOffset_def, rightOffset_def]
  congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.castSucc < q.castSucc
  · have : a ≠ Fin.last m' := fun h ↦ by
      have := Fin.le_last q; rw [← Fin.val_fin_le] at this
      rw [← Fin.val_fin_lt, Fin.val_castSucc, Fin.val_castSucc, h, Fin.val_last] at ha; omega
    simp [ha, caseAL_II_of_ne L_II this]
  · simp [ha]
theorem hatI_caseALabel_last (hL : 1 ≤ L_top) :
    hatI L_I (caseAL_II L_II) (L_top - 1) (Fin.last (m' + 1)) =
      hatI L_I L_II L_top (Fin.last (m' + 1)) \ {topRightCoord L_I L_top} := by
  ext r; simp only [hatI_last, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton,
    topRightCoord_def]; omega
theorem elemI_caseALabel_castSucc (q : Fin (m' + 1)) {a : Fin (caseAK k q.castSucc)}
    {b : Fin (k q.castSucc)} (hab : a.1 = b.1) :
    elemI (caseALabel L_I L_top I) q.castSucc a = elemI I q.castSucc b := by
  rw [elemI_def, elemI_def, caseALabel_castSucc, hab]
theorem elemI_caseALabel_last (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (hmem : topRightCoord L_I L_top ∈ I (Fin.last (m' + 1)))
    {a : Fin (caseAK k (Fin.last (m' + 1)))} {b : Fin (k (Fin.last (m' + 1)))} (hab : a.1 = b.1) :
    elemI (caseALabel L_I L_top I) (Fin.last (m' + 1)) a = elemI I (Fin.last (m' + 1)) b := by
  have := k_last_pos_of_mem hI hmem
  have hc : (I (Fin.last (m' + 1))).card = (k (Fin.last (m' + 1)) - 1) + 1 := by
    rw [hI.card_eq]; omega
  rw [elemI_def, elemI_def, caseALabel_last, ← hab]
  exact sortedElem_sdiff_max hc hmem (fun y hy ↦ ((hatI_last _ _ _ ▸ Finset.mem_Icc.mp)
    (hI.subset_hatI _ hy)).2) (by simpa [caseAK_last] using a.2)

section
variable (hL : 1 ≤ L_top) (hmem : topRightCoord L_I L_top ∈ I (Fin.last (m' + 1)))
include hL hmem
theorem isFodaManabeLabel_caseALabel (hI : IsFodaManabeLabel k L_I L_II L_top I) :
    IsFodaManabeLabel (caseAK k) L_I (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I) := by
  rw [isFodaManabeLabel_iff]; refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · rw [caseALabel_last, hatI_caseALabel_last L_I L_II hL]
      exact Finset.sdiff_subset_sdiff (hI.subset_hatI _) (Finset.Subset.refl _)
    · rw [caseALabel_castSucc, hatI_caseALabel_castSucc L_I L_II hL q]; exact hI.subset_hatI _
  · refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · rw [caseALabel_last, caseAK_last, ← hI.card_eq _,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton]
    · rw [caseALabel_castSucc, caseAK_castSucc]; exact hI.card_eq _
  · refine Fin.lastCases (fun r hr ↦ ?_) (fun q' r hr ↦ ?_) q
    · rw [Finset.mem_inter, caseALabel_castSucc, Fin.succ_last, hatI_caseALabel_last L_I L_II hL,
        Finset.mem_sdiff, Finset.mem_singleton] at hr
      rw [Fin.succ_last, caseALabel_last, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hI.inter_subset _ (Finset.mem_inter.mpr ⟨hr.1, Fin.succ_last m' ▸ hr.2.1⟩), hr.2.2⟩
    · rw [Finset.mem_inter, caseALabel_castSucc, Fin.succ_castSucc,
        hatI_caseALabel_castSucc L_I L_II hL q'.succ] at hr
      rw [Fin.succ_castSucc, caseALabel_castSucc]
      exact Fin.succ_castSucc q' ▸ hI.inter_subset q'.castSucc
        (Finset.mem_inter.mpr ⟨hr.1, Fin.succ_castSucc q' ▸ hr.2⟩)
theorem colorOfLabel_caseALabel {r : ℕ} :
    colorOfLabel L_I (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I) r =
      colorOfLabel L_I L_II L_top I r := by
  by_cases htop : r = topRightCoord L_I L_top
  · subst htop; have hm := topRight_mem_hatI L_I L_II hL
    have hmc : topRightCoord L_I L_top ∈ hatI L_I (caseAL_II L_II) (L_top - 1)
        (Fin.last m').castSucc := hatI_caseALabel_castSucc L_I L_II hL (Fin.last m') ▸
      hatI_anti L_I L_II L_top (Fin.le_last _) hm
    have hl : coordLayer L_I (caseAL_II L_II) (L_top - 1) (topRightCoord L_I L_top) =
        (Fin.last m').castSucc := (coordLayer_eq_iff (mem_Icc_of_mem_hatI hmc) _).mpr ⟨hmc, fun q
      hq ↦ by cases Fin.castSucc_injective _ hq; rw [Fin.succ_last, hatI_caseALabel_last _ _ hL]
              simp⟩
    ext; rw [colorOfLabel_def, colorOfLabel_def, hl, coordLayer_last_of_mem hm, Finset.card_filter,
      Finset.card_filter]
    conv_rhs => rw [Fin.sum_univ_castSucc (n := m' + 1)]
    conv_lhs => rw [Fin.sum_univ_castSucc (n := m' + 1)]
    simp [not_le_of_gt (Fin.castSucc_lt_last _), Fin.le_last, hmem]
  · have hhat : ∀ a : Fin (m' + 1),
        r ∈ hatI L_I (caseAL_II L_II) (L_top - 1) a.succ ↔ r ∈ hatI L_I L_II L_top a.succ :=
      Fin.lastCases (by simp [hatI_caseALabel_last L_I L_II hL, htop]) fun q ↦ by
        rw [Fin.succ_castSucc, hatI_caseALabel_castSucc L_I L_II hL q.succ]
    have hl : coordLayer L_I (caseAL_II L_II) (L_top - 1) r = coordLayer L_I L_II L_top r := by
      ext; simp [coordLayer_def, hhat]
    ext; rw [colorOfLabel_def, colorOfLabel_def, hl]; congr 1; ext p
    refine Fin.lastCases (by simp [htop]) (fun _ ↦ by simp) p
theorem activeCoords_caseALabel (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin (m' + 1)) :
    activeCoords L_I (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I) q =
      activeCoords L_I L_II L_top I q := by
  rw [activeCoords_eq_filter_colorOfLabel (isFodaManabeLabel_caseALabel L_I L_II I hL hmem hI),
    activeCoords_eq_filter_colorOfLabel hI, hatI_caseALabel_castSucc L_I L_II hL q]
  simp only [colorOfLabel_caseALabel L_I L_II I hL hmem]
theorem inducedSet_caseALabel (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin (m' + 1)) :
    inducedSet L_I (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I) q =
      inducedSet L_I L_II L_top I q := by
  rw [inducedSet_def, inducedSet_def, caseALabel_castSucc,
    activeCoords_caseALabel L_I L_II I hL hmem hI q]
theorem elemTildeI_caseALabel (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin (m' + 1))
    {a : Fin (caseAK k q.castSucc)} {b : Fin (k q.castSucc)} (hab : a.1 = b.1) :
    elemTildeI L_I (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I) q a =
      elemTildeI L_I L_II L_top I q b := by
  rw [elemTildeI_def, elemTildeI_def, inducedSet_caseALabel L_I L_II I hL hmem hI q, hab]
theorem shiftedLambdaOfColor_caseALabel {K : Type*} [AddCommGroup K] (γ : K)
    (lam : Fin (m' + 3) → K) (p : Fin (m' + 2)) : shiftedLambdaOfColor γ L_I (colorOfLabel L_I
      (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I)) lam p =
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam p := by
  rw [shiftedLambdaOfColor_def, shiftedLambdaOfColor_def]
  simp only [colorOfLabel_caseALabel L_I L_II I hL hmem]
theorem colorCount_caseALabel_castSucc (q : Fin (m' + 1)) (r : ℕ) (l : Fin (m' + 3)) :
    colorCount L_I (caseAL_II L_II) (L_top - 1) (colorOfLabel L_I (caseAL_II L_II) (L_top - 1)
      (caseALabel L_I L_top I)) q.castSucc r l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) q.castSucc r l := by
  rw [colorCount_def, colorCount_def, hatI_caseALabel_castSucc L_I L_II hL q]
  simp only [colorOfLabel_caseALabel L_I L_II I hL hmem]
theorem colorCount_caseALabel_last_of_lt {r : ℕ} (hr : r < topRightCoord L_I L_top)
    (l : Fin (m' + 3)) : colorCount L_I (caseAL_II L_II) (L_top - 1) (colorOfLabel L_I
      (caseAL_II L_II) (L_top - 1) (caseALabel L_I L_top I)) (Fin.last (m' + 1)) r l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) (Fin.last (m' + 1)) r l := by
  rw [colorCount_def, colorCount_def, hatI_caseALabel_last L_I L_II hL]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
    colorOfLabel_caseALabel L_I L_II I hL hmem]
  exact ⟨fun ⟨⟨hj, _⟩, hjr, hc⟩ ↦ ⟨hj, hjr, hc⟩,
    fun ⟨hj, hjr, hc⟩ ↦ ⟨⟨hj, (lt_of_le_of_lt hjr hr).ne⟩, hjr, hc⟩⟩
end
end

section MergedPerm
private theorem perm_castSucc_lt {k' : ℕ} (σ : Equiv.Perm (Fin (k' + 1)))
    (hσ : σ (Fin.last k') = Fin.last k') (j : Fin k') : (σ j.castSucc).1 < k' := by
  have hne : σ j.castSucc ≠ Fin.last k' := fun h ↦
    (Fin.castSucc_lt_last j).ne (σ.injective (h.trans hσ.symm))
  have := (σ j.castSucc).2; have : (σ j.castSucc).1 ≠ k' := fun hv ↦ hne (Fin.ext hv); omega
/-- Restriction of a permutation of `Fin (k' + 1)` fixing `Fin.last k'` to `Equiv.Perm (Fin k')`. -/
def permRestrictLast {k' : ℕ} (σ : Equiv.Perm (Fin (k' + 1)))
    (hσ : σ (Fin.last k') = Fin.last k') : Equiv.Perm (Fin k') where
  toFun j := ⟨(σ j.castSucc).1, perm_castSucc_lt σ hσ j⟩
  invFun j := ⟨(σ.symm j.castSucc).1, perm_castSucc_lt σ.symm (σ.symm_apply_eq.mpr hσ.symm) j⟩
  left_inv j := Fin.ext (by change (σ.symm ⟨(σ j.castSucc).1, _⟩).1 = j.1; simp)
  right_inv j := Fin.ext (by change (σ ⟨(σ.symm j.castSucc).1, _⟩).1 = j.1; simp)
@[simp] theorem permRestrictLast_castSucc {k' : ℕ} (σ : Equiv.Perm (Fin (k' + 1)))
    (hσ : σ (Fin.last k') = Fin.last k') (j : Fin k') :
    (permRestrictLast σ hσ j).castSucc = σ j.castSucc := Fin.ext rfl
/-- Extension of a permutation on `Fin k'` to `Fin (k' + 1)` fixing `Fin.last k'`. -/
def permExtendLast {k' : ℕ} (σ' : Equiv.Perm (Fin k')) : Equiv.Perm (Fin (k' + 1)) where
  toFun := Fin.lastCases (Fin.last k') fun j ↦ (σ' j).castSucc
  invFun := Fin.lastCases (Fin.last k') fun j ↦ (σ'.symm j).castSucc
  left_inv x := by refine Fin.lastCases ?_ (fun j ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun j ↦ ?_) x <;> simp
@[simp] theorem permExtendLast_last {k' : ℕ} (σ' : Equiv.Perm (Fin k')) :
    permExtendLast σ' (Fin.last k') = Fin.last k' := by simp [permExtendLast]
@[simp] theorem permExtendLast_castSucc {k' : ℕ} (σ' : Equiv.Perm (Fin k')) (j : Fin k') :
    permExtendLast σ' j.castSucc = (σ' j).castSucc := by simp [permExtendLast]
theorem mergedVar_caseA_step2 {K : Type*} [Zero K] {L₁ k' L₂ : ℕ} (y_I : Fin L₁ → K)
    (x_M : Fin (k' + 1) → K) (y_II : Fin L₂ → K) (σ : Equiv.Perm (Fin (k' + 1)))
    (hσ : σ (Fin.last k') = Fin.last k') (i : ℕ) :
    mergedVar y_I (fun j ↦ x_M (σ j)) y_II i =
      mergedVar y_I (fun j ↦ x_M (permRestrictLast σ hσ j).castSucc)
        (Fin.cons (x_M (Fin.last k')) y_II) i := by
  by_cases h0 : i = 0 ∨ L₁ + (k' + 1) + L₂ < i
  · rw [mergedVar_def, mergedVar_def]
    simp [show ¬ (1 ≤ i ∧ i ≤ L₁ + (k' + 1) + L₂) by omega,
      show ¬ (1 ≤ i ∧ i ≤ L₁ + k' + (L₂ + 1)) by omega]
  · push Not at h0; rcases lt_or_ge (i - 1) L₁ with h1 | h1
    · rw [show i = (⟨i - 1, h1⟩ : Fin L₁).1 + 1 by simp; omega, mergedVar_left, mergedVar_left]
    · rcases lt_or_ge (i - 1) (L₁ + k') with h2 | h2
      · let j : Fin k' := ⟨i - 1 - L₁, by omega⟩
        rw [show i = L₁ + j.castSucc.1 + 1 by simp [j]; omega, mergedVar_mid,
          ← permRestrictLast_castSucc σ hσ j]
        exact (mergedVar_mid y_I (fun j ↦ x_M (permRestrictLast σ hσ j).castSucc)
          (Fin.cons (x_M (Fin.last k')) y_II) j).symm
      · by_cases hm : i - 1 = L₁ + k'
        · rw [show i = L₁ + (Fin.last k').1 + 1 by simp; omega, mergedVar_mid, hσ,
            show L₁ + (Fin.last k').1 + 1 = L₁ + k' + (0 : Fin (L₂ + 1)).1 + 1 from rfl,
            mergedVar_right]; simp
        · let j : Fin L₂ := ⟨i - 1 - (L₁ + (k' + 1)), by omega⟩
          rw [show i = L₁ + (k' + 1) + j.1 + 1 by simp [j]; omega, mergedVar_right,
            show L₁ + (k' + 1) + j.1 + 1 = L₁ + k' + j.succ.1 + 1 by simp [j]; omega,
            mergedVar_right, Fin.cons_succ]
end MergedPerm
end MultiLayer

section SingleLayer
variable {k : Fin 1 → ℕ}
/-- Single-layer ($M = 1$) Case A label obtained by removing the rightmost top coordinate $L_1$. -/
def caseALabelZero (L_top : ℕ) (I : Fin 1 → Finset ℕ) : Fin 1 → Finset ℕ := fun _ ↦ I 0 \ {L_top}
theorem caseALabelZero_def (L_top : ℕ) (I : Fin 1 → Finset ℕ) :
    caseALabelZero L_top I = fun _ ↦ I 0 \ {L_top} := by rfl
@[simp, grind =] theorem caseALabelZero_apply (L_top : ℕ) (I : Fin 1 → Finset ℕ) (p : Fin 1) :
    caseALabelZero L_top I p = I 0 \ {L_top} := by rfl
theorem isFodaManabeLabel_caseALabelZero {L_top : ℕ} {I : Fin 1 → Finset ℕ} (_hL : 1 ≤ L_top)
    (hI : IsFodaManabeLabel k Fin.elim0 Fin.elim0 L_top I) (hmem : L_top ∈ I 0) :
    IsFodaManabeLabel (fun _ ↦ k 0 - 1) Fin.elim0 Fin.elim0 (L_top - 1)
      (caseALabelZero L_top I) := by
  rw [isFodaManabeLabel_iff]; refine ⟨fun p r hr ↦ ?_, fun p ↦ ?_, fun q ↦ Fin.elim0 q⟩
  · rw [Fin.eq_zero p, caseALabelZero_apply, Finset.mem_sdiff, Finset.mem_singleton] at hr
    have h0 := hI.subset_hatI 0 hr.1
    rw [← Fin.last_zero, hatI_last, leftOffset_last, topRightCoord_def, Finset.mem_Icc] at h0
    rw [Fin.eq_zero p, ← Fin.last_zero, hatI_last, leftOffset_last, topRightCoord_def,
      Finset.mem_Icc]
    simp only [Fin.sum_univ_zero, zero_add] at h0 ⊢; omega
  · rw [Fin.eq_zero p, caseALabelZero_apply, ← hI.card_eq 0,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton]
theorem elemI_caseALabelZero {L_top : ℕ} {I : Fin 1 → Finset ℕ}
    (hI : IsFodaManabeLabel k Fin.elim0 Fin.elim0 L_top I) (hmem : L_top ∈ I 0)
    {a : Fin ((fun _ : Fin 1 ↦ k 0 - 1) 0)} {b : Fin (k 0)} (hab : a.1 = b.1) :
    elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero L_top I) 0 a = elemI I 0 b := by
  have hkpos := k_last_pos_of_mem hI (by simpa [topRightCoord_def] using hmem)
  change 1 ≤ k 0 at hkpos; have hc : (I 0).card = (k 0 - 1) + 1 := by rw [hI.card_eq 0]; omega
  rw [elemI_def, elemI_def, caseALabelZero_apply, ← hab]
  exact sortedElem_sdiff_max hc hmem (fun y hy ↦ by
    have := hI.subset_hatI 0 hy; rw [← Fin.last_zero, hatI_last, leftOffset_last,
      topRightCoord_def, Finset.mem_Icc, Fin.sum_univ_zero, zero_add] at this; omega) a.2
theorem colorOfLabel_caseALabelZero {L_top : ℕ} {I : Fin 1 → Finset ℕ} {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (L_top - 1)) :
    colorOfLabel Fin.elim0 Fin.elim0 (L_top - 1) (caseALabelZero L_top I) r =
      colorOfLabel Fin.elim0 Fin.elim0 L_top I r := by
  rw [Finset.mem_Icc] at hr; ext; rw [colorOfLabel_def, colorOfLabel_def]; congr 1; ext p
  rw [Fin.eq_zero p, Fin.eq_zero (coordLayer _ _ _ _), Fin.eq_zero (coordLayer _ _ _ _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl, caseALabelZero_apply,
    Finset.mem_sdiff, Finset.mem_singleton]
  exact not_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
theorem colorCount_caseALabelZero {L_top : ℕ} {I : Fin 1 → Finset ℕ} {r : ℕ} (hr : r ≤ L_top - 1)
    (l : Fin 2) : colorCount Fin.elim0 Fin.elim0 (L_top - 1)
      (colorOfLabel Fin.elim0 Fin.elim0 (L_top - 1) (caseALabelZero L_top I)) 0 r l =
      colorCount Fin.elim0 Fin.elim0 L_top (colorOfLabel Fin.elim0 Fin.elim0 L_top I) 0 r l := by
  rw [colorCount_def, colorCount_def]; congr 1; ext j
  simp only [Finset.mem_filter, ← Fin.last_zero, hatI_last, Finset.mem_Icc, leftOffset_last,
    topRightCoord_def, Fin.sum_univ_zero, zero_add]
  exact ⟨fun ⟨⟨h1, h2⟩, hjr, _⟩ ↦ ⟨⟨h1, by omega⟩, hjr,
      by rwa [← colorOfLabel_caseALabelZero (Finset.mem_Icc.mpr ⟨h1, h2⟩)]⟩,
    fun ⟨⟨h1, _⟩, hjr, _⟩ ↦ have hj' : j ≤ L_top - 1 := le_trans hjr hr
      ⟨⟨h1, hj'⟩, hjr, by rwa [colorOfLabel_caseALabelZero (Finset.mem_Icc.mpr ⟨h1, hj'⟩)]⟩⟩
end SingleLayer
end CaseATransition

/-! ### 3. Case B label and dynamical transitions -/

section CaseBTransition
/-- Coordinate compression omitting `cut`: identity on `≤ cut`, decrement above `cut`. -/
def shiftAfter (cut r : ℕ) : ℕ := if r ≤ cut then r else r - 1
theorem shiftAfter_def (cut r : ℕ) : shiftAfter cut r = if r ≤ cut then r else r - 1 := by rfl
@[simp, grind =] theorem shiftAfter_of_le {cut r : ℕ} (hr : r ≤ cut) : shiftAfter cut r = r := by
  simp [shiftAfter_def, hr]
@[simp, grind =] theorem shiftAfter_of_gt {cut r : ℕ} (hr : cut < r) :
    shiftAfter cut r = r - 1 := by simp [shiftAfter_def, not_le_of_gt hr]
theorem shiftAfter_strictMonoOn (cut : ℕ) : ∀ ⦃x : ℕ⦄, x ≠ cut → ∀ ⦃y : ℕ⦄, y ≠ cut →
    x < y → shiftAfter cut x < shiftAfter cut y := fun _ _ _ _ _ ↦ by
  rw [shiftAfter_def, shiftAfter_def]; split_ifs <;> omega
theorem shiftAfter_injOn {S : Finset ℕ} {cut : ℕ} (hcut : cut ∉ S) :
    Set.InjOn (shiftAfter cut) S := strictMonoOn_injOn fun _ hx _ hy hxy ↦
  shiftAfter_strictMonoOn cut (fun h ↦ hcut (h ▸ hx)) (fun h ↦ hcut (h ▸ hy)) hxy
theorem shiftAfter_le_iff {cut x y : ℕ} (hy : y ≠ cut) :
    shiftAfter cut x ≤ shiftAfter cut y ↔ x ≤ y := by
  rw [shiftAfter_def, shiftAfter_def]; split_ifs <;> omega
private def unShiftAfter (cut s : ℕ) : ℕ := if s < cut then s else s + 1
private theorem unShiftAfter_ne (cut s : ℕ) : unShiftAfter cut s ≠ cut := by
  rw [unShiftAfter]; split_ifs <;> omega
private theorem shiftAfter_unShiftAfter (cut s : ℕ) : shiftAfter cut (unShiftAfter cut s) = s := by
  rw [unShiftAfter, shiftAfter_def]; split_ifs <;> omega
private theorem unShiftAfter_shiftAfter {cut r : ℕ} (hr : r ≠ cut) :
    unShiftAfter cut (shiftAfter cut r) = r := by
  rw [unShiftAfter, shiftAfter_def]; split_ifs <;> omega

section
variable {m : ℕ}
/-- Foda--Manabe label tuple in Case B, shifting coordinates strictly above $L^{\mathrm{I}}$. -/
def caseBLabel (L_I : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (p : Fin (m + 1)) : Finset ℕ :=
  if p = Fin.last m then I p else (I p).image (shiftAfter (topRightCoord L_I L_top))
theorem caseBLabel_def (L_I : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (p : Fin (m + 1)) : caseBLabel L_I L_top I p = if p = Fin.last m then I p else
      (I p).image (shiftAfter (topRightCoord L_I L_top)) := by rfl
@[simp, grind =] theorem caseBLabel_last (L_I : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) : caseBLabel L_I L_top I (Fin.last m) = I (Fin.last m) := by
  simp [caseBLabel_def]
@[simp, grind =] theorem caseBLabel_castSucc (L_I : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (q : Fin m) : caseBLabel L_I L_top I q.castSucc =
      (I q.castSucc).image (shiftAfter (topRightCoord L_I L_top)) := by
  simp [caseBLabel_def, (Fin.castSucc_lt_last q).ne]

section
variable {k : Fin (m + 1) → ℕ} {L_I L_II : Fin m → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
theorem elemI_caseBLabel_last (a : Fin (k (Fin.last m))) :
    elemI (caseBLabel L_I L_top I) (Fin.last m) a = elemI I (Fin.last m) a := by
  rw [elemI_def, elemI_def, caseBLabel_last]
theorem colorOfLabel_elemI_ne_last (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (p : Fin (m + 1)) (a : Fin (k p)) :
    colorOfLabel L_I L_II L_top I (elemI I p a) ≠ Fin.last (m + 1) := by
  have hr0 := mem_Icc_of_mem_hatI (hI.subset_hatI p (elemI_mem hI p a))
  have hle := (colorOfLabel_le_iff_mem hI hr0 ((mem_hatI_iff_le_coordLayer hr0 p).mp
    (hI.subset_hatI p (elemI_mem hI p a)))).mpr (elemI_mem hI p a)
  intro hl; rw [hl, Fin.val_last] at hle; have := p.2; omega
theorem mem_hatI_caseB_iff (hL : 1 ≤ L_top) (p : Fin (m + 1)) {r : ℕ}
    (hr : r ≠ topRightCoord L_I L_top) : shiftAfter (topRightCoord L_I L_top) r ∈
      hatI L_I L_II (L_top - 1) p ↔ r ∈ hatI L_I L_II L_top p := by
  rw [mem_hatI_iff, mem_hatI_iff, totalCoords_sub_rightOffset_eq, totalCoords_sub_rightOffset_eq,
    shiftAfter_def]
  simp only [topRightCoord_def] at hr ⊢; have := leftOffset_le_sum L_I p; split_ifs <;> omega
theorem caseBLabel_eq_image (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (hnot : topRightCoord L_I L_top ∉ I (Fin.last m)) (p : Fin (m + 1)) :
    caseBLabel L_I L_top I p = (I p).image (shiftAfter (topRightCoord L_I L_top)) := by
  refine Fin.lastCases ?_ (fun q ↦ caseBLabel_castSucc L_I L_top I q) p
  rw [caseBLabel_last]; ext r; simp only [Finset.mem_image]
  exact ⟨fun hr ↦ ⟨r, hr, shiftAfter_of_le (lt_topRightCoord_of_mem_I_last hI hnot hr).le⟩,
    fun ⟨y, hy, hyr⟩ ↦ by
      rw [shiftAfter_of_le (lt_topRightCoord_of_mem_I_last hI hnot hy).le] at hyr; exact hyr ▸ hy⟩

section
variable (hL : 1 ≤ L_top) (hI : IsFodaManabeLabel k L_I L_II L_top I)
  (hnot : topRightCoord L_I L_top ∉ I (Fin.last m))
include hL hI hnot
theorem topRightCoord_not_mem_I_of_caseB (p : Fin (m + 1)) :
    topRightCoord L_I L_top ∉ I p := fun hmem ↦
  hnot (hI.mem_of_le (Fin.le_last p) hmem (topRight_mem_hatI L_I L_II hL))
theorem isFodaManabeLabel_caseBLabel :
    IsFodaManabeLabel k L_I L_II (L_top - 1) (caseBLabel L_I L_top I) :=
  isFodaManabeLabel_of_image hI id id _ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (caseBLabel_eq_image hI hnot) (fun _ ↦ rfl)
    (fun p ↦ shiftAfter_injOn (topRightCoord_not_mem_I_of_caseB hL hI hnot p))
    (fun p _ hr ↦ mem_hatI_caseB_iff hL p fun h ↦
      topRightCoord_not_mem_I_of_caseB hL hI hnot p (h ▸ hr))
    fun q _ hr ↦ mem_hatI_caseB_iff hL q.succ fun h ↦
      topRightCoord_not_mem_I_of_caseB hL hI hnot q.castSucc (h ▸ hr)
theorem colorOfLabel_caseBLabel {r : ℕ} (hrne : r ≠ topRightCoord L_I L_top) :
    colorOfLabel L_I L_II (L_top - 1) (caseBLabel L_I L_top I)
      (shiftAfter (topRightCoord L_I L_top) r) = colorOfLabel L_I L_II L_top I r := by
  have hl : coordLayer L_I L_II (L_top - 1) (shiftAfter (topRightCoord L_I L_top) r) =
      coordLayer L_I L_II L_top r := by ext; simp [coordLayer_def, mem_hatI_caseB_iff hL _ hrne]
  have him : ∀ p, shiftAfter (topRightCoord L_I L_top) r ∈
      (I p).image (shiftAfter (topRightCoord L_I L_top)) ↔ r ∈ I p := fun p ↦
    image_inj_mem (fun _ hy h ↦ shiftAfter_strictMonoOn _ (fun he ↦
        topRightCoord_not_mem_I_of_caseB hL hI hnot p (by rw [← he]; exact hy)) hrne h)
      fun _ hy h ↦ shiftAfter_strictMonoOn _ hrne (fun he ↦
        topRightCoord_not_mem_I_of_caseB hL hI hnot p (by rw [← he]; exact hy)) h
  ext; simp [colorOfLabel_def, hl, caseBLabel_eq_image hI hnot, him]
private theorem topRightCoord_not_mem_activeCoords (q : Fin m) :
    topRightCoord L_I L_top ∉ activeCoords L_I L_II L_top I q := fun hm ↦ by
  rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff] at hm
  exact hm.elim (fun h ↦ h.2 (hatI_anti L_I L_II L_top (Fin.le_last _)
    (topRight_mem_hatI L_I L_II hL))) (topRightCoord_not_mem_I_of_caseB hL hI hnot q.succ)
theorem activeCoords_caseBLabel (q : Fin m) :
    activeCoords L_I L_II (L_top - 1) (caseBLabel L_I L_top I) q =
      (activeCoords L_I L_II L_top I q).image (shiftAfter (topRightCoord L_I L_top)) :=
  activeCoords_image_of_sub hI (isFodaManabeLabel_caseBLabel hL hI hnot) q q _
    (shiftAfter_injOn (topRightCoord_not_mem_activeCoords hL hI hnot q)) le_rfl (fun r hr ↦ by
      rw [Finset.mem_sdiff] at hr
      have hne : r ≠ topRightCoord L_I L_top := fun h ↦ hr.2 (hatI_anti L_I L_II L_top
        (Fin.le_last _) (h ▸ topRight_mem_hatI L_I L_II hL))
      exact ⟨(mem_hatI_caseB_iff hL q.castSucc hne).mpr hr.1,
        mt (mem_hatI_caseB_iff hL q.succ hne).mp hr.2⟩) (caseBLabel_eq_image hI hnot q.succ)
theorem inducedSet_caseBLabel (q : Fin m) : inducedSet L_I L_II (L_top - 1)
    (caseBLabel L_I L_top I) q = inducedSet L_I L_II L_top I q :=
  inducedSet_eq_of_image hI q q _ (caseBLabel_castSucc L_I L_top I q)
    (activeCoords_caseBLabel hL hI hnot q) fun _ hx _ hy hxy ↦ shiftAfter_strictMonoOn _
      (fun h ↦ topRightCoord_not_mem_activeCoords hL hI hnot q (by rw [← h]; exact hx))
      (fun h ↦ topRightCoord_not_mem_activeCoords hL hI hnot q (by rw [← h]; exact hy)) hxy
theorem elemTildeI_caseBLabel (q : Fin m) (a : Fin (k q.castSucc)) :
    elemTildeI L_I L_II (L_top - 1) (caseBLabel L_I L_top I) q a =
      elemTildeI L_I L_II L_top I q a := by
  rw [elemTildeI_def, elemTildeI_def, inducedSet_caseBLabel hL hI hnot q]
theorem elemI_caseBLabel (p : Fin (m + 1)) (a : Fin (k p)) :
    elemI (caseBLabel L_I L_top I) p a = shiftAfter (topRightCoord L_I L_top) (elemI I p a) := by
  rw [elemI_def, elemI_def, caseBLabel_eq_image hI hnot p]
  exact sortedElem_image_of_strictMonoOn (hI.card_eq p) (fun _ hx _ hy hxy ↦
    shiftAfter_strictMonoOn _ (fun h ↦ topRightCoord_not_mem_I_of_caseB hL hI hnot p
        (by rw [← h]; exact hx))
      (fun h ↦ topRightCoord_not_mem_I_of_caseB hL hI hnot p (by rw [← h]; exact hy)) hxy) a
theorem shiftedLambdaOfColor_caseBLabel {K : Type*} [AddCommGroup K] (γ : K)
    (lam : Fin (m + 2) → K) (p : Fin (m + 1)) :
    shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L_top - 1) (caseBLabel L_I L_top I))
      lam p = shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam p := by
  rw [shiftedLambdaOfColor_def, shiftedLambdaOfColor_def, shiftedLambda_def, shiftedLambda_def]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : leftSiteCoord L_I q j < topRightCoord L_I L_top := by
      have := leftOffset_le_sum L_I q.succ; rw [leftOffset_succ] at this
      rw [leftSiteCoord_def, topRightCoord_def]; omega
    have hc := colorOfLabel_caseBLabel hL hI hnot hlt.ne
    rw [shiftAfter_of_le hlt.le] at hc; rw [hc]
  · rfl
theorem colorOfLabel_elemI_caseBLabel (p : Fin (m + 1)) (a : Fin (k p)) :
    colorOfLabel L_I L_II (L_top - 1) (caseBLabel L_I L_top I)
        (elemI (caseBLabel L_I L_top I) p a) = colorOfLabel L_I L_II L_top I (elemI I p a) := by
  rw [elemI_caseBLabel hL hI hnot p a]
  exact colorOfLabel_caseBLabel hL hI hnot
    (fun h ↦ topRightCoord_not_mem_I_of_caseB hL hI hnot p (h ▸ elemI_mem hI p a))
theorem colorCount_caseBLabel (p : Fin (m + 1)) {r : ℕ} (hrne : r ≠ topRightCoord L_I L_top)
    {l : Fin (m + 2)} (hl : l ≠ Fin.last (m + 1)) :
    colorCount L_I L_II (L_top - 1) (colorOfLabel L_I L_II (L_top - 1) (caseBLabel L_I L_top I))
        p (shiftAfter (topRightCoord L_I L_top) r) l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) p r l := by
  have hcut : colorOfLabel L_I L_II L_top I (topRightCoord L_I L_top) = Fin.last (m + 1) :=
    (colorOfLabel_topRightCoord_eq_last_iff hL hI).mpr hnot
  refine colorCount_image_bij p p r l l _ (unShiftAfter (topRightCoord L_I L_top))
    (shiftAfter_unShiftAfter _) (fun j _ _ hj ↦ unShiftAfter_shiftAfter
      fun h ↦ hl (by rw [← hj, h, hcut])) fun s ↦ ?_
  have hs := unShiftAfter_ne (topRightCoord L_I L_top) s
  rw [← mem_hatI_caseB_iff hL p hs, ← (shiftAfter_le_iff hrne), ← colorOfLabel_caseBLabel hL hI
    hnot hs, shiftAfter_unShiftAfter]
theorem colorCount_elemI_caseBLabel (p : Fin (m + 1)) (a : Fin (k p))
    {l : Fin (m + 2)} (hl : l ≠ Fin.last (m + 1)) :
    colorCount L_I L_II (L_top - 1) (colorOfLabel L_I L_II (L_top - 1) (caseBLabel L_I L_top I))
        p (elemI (caseBLabel L_I L_top I) p a) l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) p (elemI I p a) l := by
  rw [elemI_caseBLabel hL hI hnot p a]
  exact colorCount_caseBLabel hL hI hnot p
    (fun h ↦ topRightCoord_not_mem_I_of_caseB hL hI hnot p (h ▸ elemI_mem hI p a)) hl
end
end
end
end CaseBTransition

/-! ### 4. Initial condition, empty top layer, and zero-offset transitions -/

section InitialConditionTransition
/-- Coordinate compression omitting the top-layer interval `[cut - L_top + 1, cut - 1]`. -/
def initShift (cut L_top r : ℕ) : ℕ := if r < cut then r else r - L_top + 1
theorem initShift_def (cut L_top r : ℕ) :
    initShift cut L_top r = if r < cut then r else r - L_top + 1 := by rfl
@[simp, grind =] theorem initShift_of_lt {cut L_top r : ℕ} (hr : r < cut) :
    initShift cut L_top r = r := by simp [initShift_def, hr]
@[simp, grind =] theorem initShift_of_ge {cut L_top r : ℕ} (hr : cut ≤ r) :
    initShift cut L_top r = r - L_top + 1 := by simp [initShift_def, not_lt_of_ge hr]
theorem initShift_strictMonoOn {cut a0 L_top : ℕ} (hcut : cut = a0 + L_top) (_hL : 1 ≤ L_top) :
    ∀ ⦃x : ℕ⦄, (x ≤ a0 ∨ cut ≤ x) → ∀ ⦃y : ℕ⦄, (y ≤ a0 ∨ cut ≤ y) →
      x < y → initShift cut L_top x < initShift cut L_top y := by
  subst hcut; intro _ _ _ _ _; rw [initShift_def, initShift_def]; split_ifs <;> omega
theorem initShift_injOn {S : Finset ℕ} {cut a0 L_top : ℕ} (hcut : cut = a0 + L_top)
    (hL : 1 ≤ L_top) (hS : ∀ r ∈ S, r ≤ a0 ∨ cut ≤ r) : Set.InjOn (initShift cut L_top) S :=
  strictMonoOn_injOn fun _ hx _ hy hxy ↦
    initShift_strictMonoOn hcut hL (hS _ hx) (hS _ hy) hxy
theorem initShift_le_iff {cut a0 L_top x y : ℕ} (hcut : cut = a0 + L_top) (_hL : 1 ≤ L_top)
    (hx : x ≤ a0 ∨ cut ≤ x) (hy : y ≤ a0 ∨ cut ≤ y) :
    initShift cut L_top x ≤ initShift cut L_top y ↔ x ≤ y := by
  subst hcut; rw [initShift_def, initShift_def]; split_ifs <;> omega
private def unInitShift (a0 L_top s : ℕ) : ℕ := if s ≤ a0 then s else s + L_top - 1
private theorem unInitShift_gap {cut a0 L_top s : ℕ} (hcut : cut = a0 + L_top) (hL : 1 ≤ L_top) :
    unInitShift a0 L_top s ≤ a0 ∨ cut ≤ unInitShift a0 L_top s := by
  subst hcut; rw [unInitShift]; split_ifs <;> omega
private theorem initShift_unInitShift {cut a0 L_top s : ℕ} (hcut : cut = a0 + L_top)
    (hL : 1 ≤ L_top) : initShift cut L_top (unInitShift a0 L_top s) = s := by
  subst hcut; rw [unInitShift, initShift_def]; split_ifs <;> omega
private theorem unInitShift_initShift {cut a0 L_top r : ℕ} (hcut : cut = a0 + L_top)
    (hL : 1 ≤ L_top) (hr : r ≤ a0 ∨ cut ≤ r) :
    unInitShift a0 L_top (initShift cut L_top r) = r := by
  subst hcut; rw [unInitShift, initShift_def]; split_ifs <;> omega

section InitCond
variable {m' : ℕ}
/-- Reduced Foda--Manabe label tuple after eliminating the top layer in the initial condition. -/
def initCondLabel (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (p : Fin (m' + 1)) : Finset ℕ :=
  (I p.castSucc).image (initShift (topRightCoord L_I L_top) L_top)
theorem initCondLabel_def (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (p : Fin (m' + 1)) : initCondLabel L_I L_top I p =
      (I p.castSucc).image (initShift (topRightCoord L_I L_top) L_top) := by rfl
/-- Reduced multiplicity tuple `k_1, ..., k_{M-1}` for the $\mathfrak{gl}_M$ initial condition. -/
def initK (k : Fin (m' + 2) → ℕ) (p : Fin (m' + 1)) : ℕ := k p.castSucc
theorem initK_def (k : Fin (m' + 2) → ℕ) (p : Fin (m' + 1)) : initK k p = k p.castSucc := by rfl
@[simp, grind =] theorem initK_apply (k : Fin (m' + 2) → ℕ) (p : Fin (m' + 1)) :
    initK k p = k p.castSucc := by rfl
/-- Reduced left-site counts `L_1^{\mathrm{I}}, ..., L_{M-2}^{\mathrm{I}}`. -/
def initL_I (L_I : Fin (m' + 1) → ℕ) (q : Fin m') : ℕ := L_I q.castSucc
theorem initL_I_def (L_I : Fin (m' + 1) → ℕ) (q : Fin m') :
    initL_I L_I q = L_I q.castSucc := by rfl
@[simp, grind =] theorem initL_I_apply (L_I : Fin (m' + 1) → ℕ) (q : Fin m') :
    initL_I L_I q = L_I q.castSucc := by rfl
/-- Reduced right-site counts `L_1^{\mathrm{II}}, ..., L_{M-2}^{\mathrm{II}}`. -/
def initL_II (L_II : Fin (m' + 1) → ℕ) (q : Fin m') : ℕ := L_II q.castSucc
theorem initL_II_def (L_II : Fin (m' + 1) → ℕ) (q : Fin m') :
    initL_II L_II q = L_II q.castSucc := by rfl
@[simp, grind =] theorem initL_II_apply (L_II : Fin (m' + 1) → ℕ) (q : Fin m') :
    initL_II L_II q = L_II q.castSucc := by rfl
/-- Reduced top-layer site count $L_{M-1}^{\mathrm{I}} + 1 + L_{M-1}^{\mathrm{II}}$. -/
def initL_top (L_I L_II : Fin (m' + 1) → ℕ) : ℕ := L_I (Fin.last m') + 1 + L_II (Fin.last m')
theorem initL_top_def (L_I L_II : Fin (m' + 1) → ℕ) :
    initL_top L_I L_II = L_I (Fin.last m') + 1 + L_II (Fin.last m') := by rfl

private theorem topRight_eq_add (L_I : Fin (m' + 1) → ℕ) (L_top : ℕ) :
    topRightCoord L_I L_top = leftOffset L_I (Fin.last (m' + 1)) + L_top := by
  rw [topRightCoord_def, leftOffset_last]
private theorem sum_pi_apply {ι κ K : Type*} [AddCommMonoid K] (s : Finset ι)
    (f : ι → κ → K) (x : κ) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with | empty => simp | insert _ _ ha ih => simp [ha, ih]
private theorem shiftedLambdaOfColor_reduce {K : Type*} [AddCommGroup K] (γ : K)
    (L_I : Fin (m' + 1) → ℕ) (col : ℕ → Fin (m' + 3)) (col' : ℕ → Fin (m' + 2))
    (hcol : ∀ (q : Fin m') (j : Fin (initL_I L_I q)),
      (col' (leftSiteCoord (initL_I L_I) q j)).castSucc =
        col (leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j)))
    (lam : Fin (m' + 3) → K) (p : Fin (m' + 1)) (i : Fin (m' + 2)) :
    shiftedLambdaOfColor γ (initL_I L_I) col'
        (fun j ↦ shiftedLambdaOfColor γ L_I col lam (Fin.last m').castSucc j.castSucc) p i =
      shiftedLambdaOfColor γ L_I col lam p.castSucc i.castSucc := by
  rw [shiftedLambdaOfColor_def, shiftedLambdaOfColor_def, shiftedLambdaOfColor_def,
    shiftedLambda_def, shiftedLambda_def, shiftedLambda_def]
  simp only [Pi.add_apply, sum_pi_apply, apply_ite (fun f : Fin _ → K ↦ f i),
    apply_ite (fun f : Fin _ → K ↦ f i.castSucc), Pi.zero_apply]
  rw [add_assoc, Fin.sum_univ_castSucc (n := m'), Fin.sum_univ_castSucc (n := m')]
  have h0 : (∑ q : Fin m', if Fin.last m' ≤ q.castSucc then ∑ j : Fin (L_I q.castSucc),
      (Pi.single (col (leftSiteCoord L_I q.castSucc j)) γ : Fin (m' + 3) → K) i.castSucc
      else 0) = 0 := Finset.sum_eq_zero fun q _ ↦ by simp [not_le_of_gt (Fin.castSucc_lt_last q)]
  simp only [le_refl, ↓reduceIte, Fin.castSucc_le_castSucc_iff, Fin.le_last, h0, zero_add]
  congr 1; rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs
  · refine Fintype.sum_equiv ⟨Fin.cast (initL_I_apply L_I q),
      Fin.cast (initL_I_apply L_I q).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun j ↦ ?_
    change (Pi.single (col' (leftSiteCoord (initL_I L_I) q j)) γ : Fin (m' + 2) → K) i =
      (Pi.single (col (leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))) γ :
        Fin (m' + 3) → K) i.castSucc
    simp only [Pi.single_apply, ← hcol q j, Fin.castSucc_inj]
  · rfl

theorem leftOffset_initL_I (L_I : Fin (m' + 1) → ℕ) (p : Fin (m' + 1)) :
    leftOffset (initL_I L_I) p = leftOffset L_I p.castSucc := by
  rw [leftOffset_def, leftOffset_def, Fin.sum_univ_castSucc]
  simp [not_lt_of_ge (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last p)), initL_I_apply]
theorem rightOffset_initL_II (L_II : Fin (m' + 1) → ℕ) (p : Fin (m' + 1)) :
    rightOffset (initL_II L_II) p = rightOffset L_II p.castSucc := by
  rw [rightOffset_def, rightOffset_def, Fin.sum_univ_castSucc]
  simp [not_lt_of_ge (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last p)), initL_II_apply]
theorem totalCoords_initCond (L_I L_II : Fin (m' + 1) → ℕ) (L_top : ℕ) :
    totalCoords (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) =
      totalCoords L_I L_II L_top - L_top + 1 := by
  rw [totalCoords_def, totalCoords_def, initL_top_def, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (f := L_II)]; simp only [initL_I_apply, initL_II_apply]; omega
theorem mem_hatI_initCond_iff {L_I L_II : Fin (m' + 1) → ℕ} {L_top : ℕ} (_hL : 1 ≤ L_top)
    (p : Fin (m' + 1)) {r : ℕ}
    (hr : r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r) :
    initShift (topRightCoord L_I L_top) L_top r ∈
        hatI (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) p ↔
      r ∈ hatI L_I L_II L_top p.castSucc := by
  rw [mem_hatI_iff, mem_hatI_iff, leftOffset_initL_I, rightOffset_initL_II,
    totalCoords_initCond L_I L_II L_top, initShift_def, topRightCoord_def]
  have := leftOffset_le_sum L_I p.castSucc; have := rightOffset_le_sum L_II p.castSucc
  have := totalCoords_def L_I L_II L_top
  rw [leftOffset_last, topRightCoord_def] at hr; split_ifs <;> omega

section
variable {k : Fin (m' + 2) → ℕ} {L_I L_II : Fin (m' + 1) → ℕ} {L_top : ℕ}
  {I : Fin (m' + 2) → Finset ℕ}
theorem mem_I_castSucc_gap (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (hk : k (Fin.last (m' + 1)) = 1) (hmem : topRightCoord L_I L_top ∈ I (Fin.last (m' + 1)))
    (p : Fin (m' + 1)) {r : ℕ} (hr : r ∈ I p.castSucc) :
    r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r := by
  by_contra hnot; push Not at hnot
  have hl := hI.mem_of_le (Fin.le_last _) hr
    (by rw [hatI_last, Finset.mem_Icc]; exact ⟨by omega, hnot.2.le⟩)
  rw [I_last_eq_singleton_of_k_one hI hk hmem, Finset.mem_singleton] at hl; omega
private theorem activeCoords_gap (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (hk : k (Fin.last (m' + 1)) = 1) (hmem : topRightCoord L_I L_top ∈ I (Fin.last (m' + 1)))
    (q : Fin (m' + 1)) {r : ℕ} (hr : r ∈ activeCoords L_I L_II L_top I q) :
    r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r := by
  rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff] at hr
  rcases hr with ⟨_, h2⟩ | h2
  · by_contra hn; push Not at hn
    exact h2 (hatI_anti L_I L_II L_top (Fin.le_last _)
      (by rw [hatI_last, Finset.mem_Icc]; exact ⟨by omega, hn.2.le⟩))
  · refine Fin.lastCases (fun h ↦ ?_) (fun q' h ↦ ?_) q h2
    · rw [Fin.succ_last, I_last_eq_singleton_of_k_one hI hk hmem, Finset.mem_singleton] at h
      exact Or.inr h.ge
    · exact mem_I_castSucc_gap hI hk hmem q'.succ (Fin.succ_castSucc q' ▸ h)

section
variable (hL : 1 ≤ L_top) (hI : IsFodaManabeLabel k L_I L_II L_top I)
  (hk : k (Fin.last (m' + 1)) = 1) (hmem : topRightCoord L_I L_top ∈ I (Fin.last (m' + 1)))
include hL hI hk hmem
theorem isFodaManabeLabel_initCondLabel :
    IsFodaManabeLabel (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
      (initCondLabel L_I L_top I) :=
  isFodaManabeLabel_of_image hI Fin.castSucc Fin.castSucc _ Fin.succ_castSucc (fun _ ↦ rfl)
    (initCondLabel_def L_I L_top I) (initK_apply k)
    (fun p ↦ initShift_injOn (topRight_eq_add L_I L_top) hL
      fun _ hr ↦ mem_I_castSucc_gap hI hk hmem p hr)
    (fun p _ hr ↦ mem_hatI_initCond_iff hL p (mem_I_castSucc_gap hI hk hmem p hr))
    fun q _ hr ↦ Fin.succ_castSucc q ▸
      mem_hatI_initCond_iff hL q.succ (mem_I_castSucc_gap hI hk hmem q.castSucc hr)
theorem activeCoords_initCondLabel (q : Fin m') :
    activeCoords (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I L_top I) q =
      (activeCoords L_I L_II L_top I q.castSucc).image
        (initShift (topRightCoord L_I L_top) L_top) :=
  activeCoords_image_of_sub hI (isFodaManabeLabel_initCondLabel hL hI hk hmem) q.castSucc q _
    (initShift_injOn (topRight_eq_add L_I L_top) hL fun _ ↦ activeCoords_gap hI hk hmem _)
    (by simp [initL_I_apply, initL_II_apply, initK_apply]) (fun r hr ↦ by
      rw [Finset.mem_sdiff] at hr
      have hg : r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r :=
        activeCoords_gap hI hk hmem q.castSucc (activeCoords_def _ _ _ _ _ ▸ Finset.mem_union_left
          _ (Finset.mem_sdiff.mpr hr))
      refine ⟨(mem_hatI_initCond_iff hL q.castSucc hg).mpr hr.1, ?_⟩
      rw [mem_hatI_initCond_iff hL q.succ hg, ← Fin.succ_castSucc]; exact hr.2)
    (by rw [initCondLabel_def, Fin.succ_castSucc])
theorem inducedSet_initCondLabel (q : Fin m') : inducedSet (initL_I L_I) (initL_II L_II)
    (initL_top L_I L_II) (initCondLabel L_I L_top I) q = inducedSet L_I L_II L_top I q.castSucc :=
  inducedSet_eq_of_image hI q.castSucc q _ (initCondLabel_def L_I L_top I q.castSucc)
    (activeCoords_initCondLabel hL hI hk hmem q) fun _ hx _ hy hxy ↦
      initShift_strictMonoOn (topRight_eq_add L_I L_top) hL
        (activeCoords_gap hI hk hmem q.castSucc hx)
        (activeCoords_gap hI hk hmem q.castSucc hy) hxy
theorem elemTildeI_initCondLabel (q : Fin m') {a : Fin (initK k q.castSucc)}
    {b : Fin (k q.castSucc.castSucc)} (hab : a.1 = b.1) :
    elemTildeI (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I L_top I) q a = elemTildeI L_I L_II L_top I q.castSucc b := by
  rw [elemTildeI_def, elemTildeI_def, inducedSet_initCondLabel hL hI hk hmem q, hab]
theorem elemI_initCondLabel (p : Fin (m' + 1)) {a : Fin (initK k p)} {b : Fin (k p.castSucc)}
    (hab : a.1 = b.1) : elemI (initCondLabel L_I L_top I) p a =
      initShift (topRightCoord L_I L_top) L_top (elemI I p.castSucc b) := by
  rw [elemI_def, elemI_def, initCondLabel_def, hab]
  exact sortedElem_image_of_strictMonoOn (hI.card_eq p.castSucc) (fun _ hx _ hy hxy ↦
    initShift_strictMonoOn (topRight_eq_add L_I L_top) hL
      (mem_I_castSucc_gap hI hk hmem p hx) (mem_I_castSucc_gap hI hk hmem p hy) hxy) b
theorem elemI_initCondLabel_last {a : Fin (initK k (Fin.last m'))}
    {b : Fin (k (Fin.last m').castSucc)} (hab : a.1 = b.1) :
    elemI (initCondLabel L_I L_top I) (Fin.last m') a =
      leftOffset (initL_I L_I) (Fin.last m') + elemTildeI L_I L_II L_top I (Fin.last m') b := by
  have hc := topRight_eq_add L_I L_top
  have himg : (activeCoords L_I L_II L_top I (Fin.last m')).image
      (initShift (topRightCoord L_I L_top) L_top) =
      hatI (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) (Fin.last m') := by
    refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
    · rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      rw [mem_hatI_initCond_iff hL _ (activeCoords_gap hI hk hmem _ hr)]
      rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff] at hr
      exact hr.elim (·.1) fun h ↦ hatI_anti L_I L_II L_top (Fin.le_last _) (hI.subset_hatI _ h)
    · rw [Finset.card_image_of_injOn (initShift_injOn hc hL fun _ ↦ activeCoords_gap hI hk hmem _),
        card_hatI_last, card_activeCoords hI, Fin.succ_last, hk, initL_top_def]
  refine elemI_reduce_last_of_rank_eq hI _ (initCondLabel_def L_I L_top I (Fin.last m'))
    (leftOffset (initL_I L_I) (Fin.last m')) (fun r hr ↦ ?_) hab
  have ha := subset_activeCoords hI (Fin.last m') hr
  rw [← rankInSet_image_of_strictMonoOn (fun _ hx _ hy hxy ↦ initShift_strictMonoOn hc hL
    (activeCoords_gap hI hk hmem (Fin.last m') hx)
    (activeCoords_gap hI hk hmem (Fin.last m') hy) hxy) ha, himg, hatI_last]
  exact rankInSet_Icc_add (hatI_last _ _ _ ▸ himg ▸ Finset.mem_image_of_mem _ ha)
theorem colorOfLabel_initCondLabel {r : ℕ}
    (hr : r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r) :
    (colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I L_top I) (initShift (topRightCoord L_I L_top) L_top r)).castSucc =
      colorOfLabel L_I L_II L_top I r := by
  have hc := topRight_eq_add L_I L_top
  have hI_iff : ∀ p : Fin (m' + 1),
      initShift (topRightCoord L_I L_top) L_top r ∈ initCondLabel L_I L_top I p ↔
        r ∈ I p.castSucc := fun p ↦ by
    rw [initCondLabel_def]
    exact image_inj_mem (fun _ hy h ↦ initShift_strictMonoOn hc hL
        (mem_I_castSucc_gap hI hk hmem p hy) hr h)
      fun _ hy h ↦ initShift_strictMonoOn hc hL hr (mem_I_castSucc_gap hI hk hmem p hy) h
  by_cases htop : r = topRightCoord L_I L_top
  · subst htop; have hm := topRight_mem_hatI L_I L_II hL
    have hmJ : initShift (topRightCoord L_I L_top) L_top (topRightCoord L_I L_top) ∈
        hatI (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) (Fin.last m') :=
      (mem_hatI_initCond_iff hL _ hr).mpr (hatI_anti L_I L_II L_top (Fin.le_last _) hm)
    ext; simp only [Fin.val_castSucc, colorOfLabel_def, coordLayer_last_of_mem hmJ,
      coordLayer_last_of_mem hm, Finset.card_filter, Fin.sum_univ_castSucc (n := m' + 1)]
    simp only [Fin.le_last, true_and, hI_iff]; simp [hmem]
  · exact colorOfLabel_reduce_of_not_mem_top (by
        rw [hatI_last, Finset.mem_Icc]; omega) (fun a ↦ mem_hatI_initCond_iff hL a.succ hr) hI_iff
theorem colorOfLabel_elemI_initCondLabel (p : Fin (m' + 1)) {a : Fin (initK k p)}
    {b : Fin (k p.castSucc)} (hab : a.1 = b.1) : (colorOfLabel (initL_I L_I) (initL_II L_II)
      (initL_top L_I L_II) (initCondLabel L_I L_top I) (elemI (initCondLabel L_I L_top I) p
        a)).castSucc = colorOfLabel L_I L_II L_top I (elemI I p.castSucc b) := by
  rw [elemI_initCondLabel hL hI hk hmem p hab]
  exact colorOfLabel_initCondLabel hL hI hk hmem
    (mem_I_castSucc_gap hI hk hmem p (elemI_mem hI p.castSucc b))
theorem shiftedLambdaOfColor_initCondLabel {K : Type*} [AddCommGroup K] (γ : K)
    (lam : Fin (m' + 3) → K) (p : Fin (m' + 1)) (i : Fin (m' + 2)) :
    shiftedLambdaOfColor γ (initL_I L_I) (colorOfLabel (initL_I L_I) (initL_II L_II)
        (initL_top L_I L_II) (initCondLabel L_I L_top I)) (fun j ↦ shiftedLambdaOfColor γ L_I
        (colorOfLabel L_I L_II L_top I) lam (Fin.last m').castSucc j.castSucc) p i =
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam p.castSucc i.castSucc := by
  refine shiftedLambdaOfColor_reduce γ L_I _ _ (fun q j ↦ ?_) lam p i
  have hc : leftSiteCoord (initL_I L_I) q j =
      leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) := by
    rw [leftSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I]; rfl
  have hle : leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) ≤
      leftOffset L_I (Fin.last (m' + 1)) := by
    have h1 := leftOffset_mono L_I (Fin.le_last q.castSucc.succ); rw [leftOffset_succ] at h1
    have hj := (Fin.cast (initL_I_apply L_I q) j).isLt; rw [leftSiteCoord_def]; omega
  have hlt : leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) <
      topRightCoord L_I L_top := by rw [leftOffset_last] at hle; rw [topRightCoord_def]; omega
  have h0 := colorOfLabel_initCondLabel hL hI hk hmem (Or.inl hle)
  conv_lhs at h0 => rw [initShift_of_lt hlt, ← hc]
  exact h0
theorem colorCount_initCondLabel (p : Fin (m' + 1)) {r : ℕ}
    (hr : r ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ r)
    (l : Fin (m' + 2)) :
    colorCount (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (initCondLabel L_I L_top I)) p (initShift (topRightCoord L_I L_top) L_top r) l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) p.castSucc r l.castSucc := by
  have hc := topRight_eq_add L_I L_top
  have hgap : ∀ j ∈ hatI L_I L_II L_top p.castSucc, j ≤ r →
      colorOfLabel L_I L_II L_top I j = l.castSucc →
      j ≤ leftOffset L_I (Fin.last (m' + 1)) ∨ topRightCoord L_I L_top ≤ j := fun j _ _ hj ↦ by
    by_contra hnot; push Not at hnot
    have hm : j ∈ hatI L_I L_II L_top (Fin.last (m' + 1)) := by
      rw [hatI_last, Finset.mem_Icc]; exact ⟨by omega, hnot.2.le⟩
    have hni : j ∉ I (Fin.last (m' + 1)) := by
      rw [I_last_eq_singleton_of_k_one hI hk hmem, Finset.mem_singleton]; omega
    exact (Fin.castSucc_lt_last l).ne (hj.symm.trans ((colorOfLabel_top_eq_last_iff hI hm).mpr hni))
  refine colorCount_image_bij p.castSucc p r l.castSucc l _
    (unInitShift (leftOffset L_I (Fin.last (m' + 1))) L_top)
    (fun s ↦ initShift_unInitShift hc hL (s := s))
    (fun j h1 h2 h3 ↦ unInitShift_initShift hc hL (hgap j h1 h2 h3)) fun s ↦ ?_
  have hg := unInitShift_gap (s := s) hc hL
  rw [← mem_hatI_initCond_iff hL p hg, ← initShift_le_iff hc hL hg hr,
    ← colorOfLabel_initCondLabel hL hI hk hmem hg, initShift_unInitShift hc hL,
    Fin.castSucc_inj]
theorem colorCount_elemI_initCondLabel (p : Fin (m' + 1)) {a : Fin (initK k p)}
    {b : Fin (k p.castSucc)} (hab : a.1 = b.1) (l : Fin (m' + 2)) :
    colorCount (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (initCondLabel L_I L_top I)) p (elemI (initCondLabel L_I L_top I) p a) l =
      colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I)
        p.castSucc (elemI I p.castSucc b) l.castSucc := by
  rw [elemI_initCondLabel hL hI hk hmem p hab]
  exact colorCount_initCondLabel hL hI hk hmem p
    (mem_I_castSucc_gap hI hk hmem p (elemI_mem hI p.castSucc b)) l
end
end
end InitCond

section EmptyTopLayer
variable {m' : ℕ}
/-- Reduced top-layer site count $L_{M-1}^{\mathrm{I}} + L_{M-1}^{\mathrm{II}}$ when $L_M = 0$. -/
def topZeroL_top (L_I L_II : Fin (m' + 1) → ℕ) : ℕ := L_I (Fin.last m') + L_II (Fin.last m')
theorem topZeroL_top_def (L_I L_II : Fin (m' + 1) → ℕ) :
    topZeroL_top L_I L_II = L_I (Fin.last m') + L_II (Fin.last m') := by rfl
/-- Reduced Foda--Manabe label tuple when $L_M = 0$, dropping the empty top layer. -/
def topZeroLabel (I : Fin (m' + 2) → Finset ℕ) (p : Fin (m' + 1)) : Finset ℕ := I p.castSucc
theorem topZeroLabel_def (I : Fin (m' + 2) → Finset ℕ) (p : Fin (m' + 1)) :
    topZeroLabel I p = I p.castSucc := by rfl
@[simp, grind =] theorem topZeroLabel_apply (I : Fin (m' + 2) → Finset ℕ) (p : Fin (m' + 1)) :
    topZeroLabel I p = I p.castSucc := by rfl

section
variable {k : Fin (m' + 2) → ℕ} (L_I L_II : Fin (m' + 1) → ℕ) (I : Fin (m' + 2) → Finset ℕ)
theorem totalCoords_topZero :
    totalCoords (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) =
      totalCoords L_I L_II 0 := by
  rw [totalCoords_def, totalCoords_def, topZeroL_top_def, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (f := L_II)]; simp only [initL_I_apply, initL_II_apply]; omega
theorem hatI_topZeroLabel (p : Fin (m' + 1)) :
    hatI (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) p = hatI L_I L_II 0 p.castSucc := by
  rw [hatI_def, hatI_def, leftOffset_initL_I, rightOffset_initL_II, totalCoords_topZero]
theorem activeCoords_topZeroLabel (q : Fin m') :
    activeCoords (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (topZeroLabel I) q =
      activeCoords L_I L_II 0 I q.castSucc := by
  rw [activeCoords_def, activeCoords_def, hatI_topZeroLabel, hatI_topZeroLabel,
    topZeroLabel_apply, Fin.succ_castSucc]
theorem inducedSet_topZeroLabel (q : Fin m') :
    inducedSet (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (topZeroLabel I) q =
      inducedSet L_I L_II 0 I q.castSucc := by
  rw [inducedSet_def, inducedSet_def, topZeroLabel_apply, activeCoords_topZeroLabel]
theorem elemTildeI_topZeroLabel (q : Fin m') {a : Fin (initK k q.castSucc)}
    {b : Fin (k q.castSucc.castSucc)} (hab : a.1 = b.1) :
    elemTildeI (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (topZeroLabel I) q a =
      elemTildeI L_I L_II 0 I q.castSucc b := by
  rw [elemTildeI_def, elemTildeI_def, inducedSet_topZeroLabel, hab]
theorem elemI_topZeroLabel (p : Fin (m' + 1)) {a : Fin (initK k p)} {b : Fin (k p.castSucc)}
    (hab : a.1 = b.1) : elemI (topZeroLabel I) p a = elemI I p.castSucc b := by
  rw [elemI_def, elemI_def, topZeroLabel_apply, hab]
theorem colorOfLabel_topZeroLabel (r : ℕ) :
    (colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (topZeroLabel I) r).castSucc = colorOfLabel L_I L_II 0 I r :=
  colorOfLabel_reduce_of_not_mem_top (by
      rw [hatI_last, leftOffset_last, topRightCoord_def, Finset.mem_Icc]; omega)
    (fun a ↦ by rw [hatI_topZeroLabel]) (fun _ ↦ Iff.rfl)
theorem shiftedLambdaOfColor_topZeroLabel {K : Type*} [AddCommGroup K] (γ : K)
    (lam : Fin (m' + 3) → K) (p : Fin (m' + 1)) (i : Fin (m' + 2)) :
    shiftedLambdaOfColor γ (initL_I L_I)
        (colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (topZeroLabel I))
        (fun j ↦ shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I)
          lam (Fin.last m').castSucc j.castSucc) p i =
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam p.castSucc i.castSucc := by
  refine shiftedLambdaOfColor_reduce γ L_I _ _ (fun q j ↦ ?_) lam p i
  have hc : leftSiteCoord (initL_I L_I) q j =
      leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) := by
    rw [leftSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I]; rfl
  rw [hc, colorOfLabel_topZeroLabel]
theorem colorCount_topZeroLabel (p : Fin (m' + 1)) (r : ℕ) (l : Fin (m' + 2)) :
    colorCount (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (topZeroLabel I))
        p r l = colorCount L_I L_II 0 (colorOfLabel L_I L_II 0 I) p.castSucc r l.castSucc := by
  rw [colorCount_def, colorCount_def, hatI_topZeroLabel]; congr 1; ext j
  simp only [Finset.mem_filter, ← colorOfLabel_topZeroLabel L_I L_II I j, Fin.castSucc_inj]
end
theorem isFodaManabeLabel_topZeroLabel {k : Fin (m' + 2) → ℕ} {L_I L_II : Fin (m' + 1) → ℕ}
    {I : Fin (m' + 2) → Finset ℕ} (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    IsFodaManabeLabel (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
      (topZeroLabel I) :=
  isFodaManabeLabel_of_image hI Fin.castSucc Fin.castSucc id Fin.succ_castSucc (fun _ ↦ rfl)
    (fun p ↦ by rw [topZeroLabel_apply, Finset.image_id]) (initK_apply k)
    (fun _ ↦ Set.injOn_id _) (fun p _ _ ↦ by rw [hatI_topZeroLabel]; rfl)
    fun q _ _ ↦ by rw [hatI_topZeroLabel]; rfl
theorem elemI_topZeroLabel_last {k : Fin (m' + 2) → ℕ} {L_I L_II : Fin (m' + 1) → ℕ}
    {I : Fin (m' + 2) → Finset ℕ} (hI : IsFodaManabeLabel k L_I L_II 0 I)
    {a : Fin (initK k (Fin.last m'))} {b : Fin (k (Fin.last m').castSucc)} (hab : a.1 = b.1) :
    elemI (topZeroLabel I) (Fin.last m') a =
      leftOffset (initL_I L_I) (Fin.last m') + elemTildeI L_I L_II 0 I (Fin.last m') b := by
  have hact : activeCoords L_I L_II 0 I (Fin.last m') =
      hatI (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (Fin.last m') := by
    rw [activeCoords_def, Fin.succ_last, hatI_last, leftOffset_last, topRightCoord_def,
      (eq_empty_of_L_top_zero hI rfl).1, Finset.Icc_eq_empty (by omega), Finset.sdiff_empty,
      Finset.union_empty, hatI_topZeroLabel]
  refine elemI_reduce_last_of_rank_eq hI id
    (by rw [Finset.image_id, topZeroLabel_apply]) _ (fun r hr ↦ ?_) hab
  have hhat : r ∈ hatI (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) (Fin.last m') := by
    rw [hatI_topZeroLabel]; exact hI.subset_hatI _ hr
  rw [hact, hatI_last]; exact rankInSet_Icc_add (hatI_last _ _ _ ▸ hhat)
end EmptyTopLayer

section ZeroOffsets
variable {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
@[simp, grind =] theorem hatI_zero_offsets (p : Fin (m + 1)) :
    hatI (0 : Fin m → ℕ) (0 : Fin m → ℕ) L_top p = Finset.Icc 1 L_top := by
  simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def]
@[simp, grind =] theorem activeCoords_zero_offsets (q : Fin m) :
    activeCoords (0 : Fin m → ℕ) (0 : Fin m → ℕ) L_top I q = I q.succ := by
  rw [activeCoords_def, hatI_zero_offsets, hatI_zero_offsets, Finset.sdiff_self, Finset.empty_union]
private theorem rankInSet_elemI (hI : IsFodaManabeLabel k (0 : Fin m → ℕ) 0 L_top I)
    (p : Fin (m + 1)) (b : Fin (k p)) : rankInSet (I p) (elemI I p b) = b.1 + 1 := by
  rw [rankInSet_def, ← image_elemI hI p, Finset.filter_image]
  simp only [(elemI_strictMono hI p).le_iff_le]
  rw [Finset.card_image_of_injective _ (elemI_strictMono hI p).injective,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  have him : (Finset.univ.filter fun c : Fin (k p) ↦ c ≤ b).image Fin.val =
      Finset.range (b.1 + 1) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, ← Fin.val_fin_le]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ hx ▸ by omega, fun hx ↦ ⟨⟨x, by omega⟩, by simp; omega, rfl⟩⟩
  rw [him, Finset.card_range]
private theorem exists_elemI_succ_eq_elemTildeI
    (hI : IsFodaManabeLabel k (0 : Fin m → ℕ) 0 L_top I) (q : Fin m) (a : Fin (k q.castSucc)) :
    ∃ b₀ : Fin (k q.succ),
      elemI I q.succ b₀ = elemI I q.castSucc a ∧ b₀.1 + 1 = elemTildeI 0 0 L_top I q a := by
  have hmem : elemI I q.castSucc a ∈ I q.succ := hI.inter_subset q (Finset.mem_inter.mpr
    ⟨elemI_mem hI q.castSucc a, by
      rw [hatI_zero_offsets]; simpa using hI.subset_hatI q.castSucc (elemI_mem hI q.castSucc a)⟩)
  rw [← image_elemI hI q.succ, Finset.mem_image] at hmem; rcases hmem with ⟨b₀, _, hb₀⟩
  exact ⟨b₀, hb₀, by rw [elemTildeI_eq_rankInSet hI q a, activeCoords_zero_offsets, ← hb₀,
    rankInSet_elemI hI q.succ b₀]⟩
section
variable (hI : IsFodaManabeLabel k (0 : Fin m → ℕ) 0 L_top I)
include hI
theorem elemTildeI_zero_offsets_eq_iff (q : Fin m) (a : Fin (k q.castSucc)) (b : Fin (k q.succ)) :
    elemI I q.succ b = elemI I q.castSucc a ↔ b.1 + 1 = elemTildeI 0 0 L_top I q a := by
  rcases exists_elemI_succ_eq_elemTildeI hI q a with ⟨b₀, hb₀, hrk⟩
  rw [← hb₀, ← hrk, (elemI_strictMono hI q.succ).injective.eq_iff, Fin.ext_iff]; omega
theorem elemTildeI_zero_offsets_lt_iff (q : Fin m) (a : Fin (k q.castSucc)) (b : Fin (k q.succ)) :
    elemI I q.succ b < elemI I q.castSucc a ↔ b.1 + 1 < elemTildeI 0 0 L_top I q a := by
  rcases exists_elemI_succ_eq_elemTildeI hI q a with ⟨b₀, hb₀, hrk⟩
  rw [← hb₀, ← hrk, (elemI_strictMono hI q.succ).lt_iff_lt, Fin.lt_def]; omega
theorem elemTildeI_zero_offsets_gt_iff (q : Fin m) (a : Fin (k q.castSucc)) (b : Fin (k q.succ)) :
    elemI I q.castSucc a < elemI I q.succ b ↔ elemTildeI 0 0 L_top I q a < b.1 + 1 := by
  rcases exists_elemI_succ_eq_elemTildeI hI q a with ⟨b₀, hb₀, hrk⟩
  rw [← hb₀, ← hrk, (elemI_strictMono hI q.succ).lt_iff_lt, Fin.lt_def]; omega
end
theorem colorCount_zero_offsets (col : ℕ → Fin (m + 2)) (p : Fin (m + 1)) (r : ℕ)
    (l : Fin (m + 2)) : colorCount (0 : Fin m → ℕ) 0 L_top col p r l =
      colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) r l := by
  rw [colorCount_def, colorCount_def, hatI_zero_offsets, hatI_zero_offsets]
end ZeroOffsets
end InitialConditionTransition
end Papers.arxiv_2412_13561
