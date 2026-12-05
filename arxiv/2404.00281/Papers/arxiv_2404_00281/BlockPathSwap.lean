/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.PairedPathFamily

/-!
# Block-Path Collision Pickers, `swapUTails`, and `swapVPrefixes`

Defines the Stage 1 (`swapUTails`) and Stage 2 (`swapVPrefixes`) surgery operations on
`PairedPathFamily`, together with admissibility preservation, index bijection helpers
(`swapIdxSum`), and path-weight preservation (`weight_swapUTails`, `weight_swapVPrefixes`).
All declarations live in `namespace Papers.arxiv_2404_00281`.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

section BlockPathSwap

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}

/-- Smallest two distinct elements of a finite linearly ordered set `S` of cardinality `≥ 2`. -/
def twoSmallest {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (hcard : 2 ≤ S.card) : {ab : ι × ι // ab.1 < ab.2 ∧ ab.1 ∈ S ∧ ab.2 ∈ S ∧
      ∀ x ∈ S, x = ab.1 ∨ ab.2 ≤ x} := by
  classical
  have hS1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hS1
  have ha : a ∈ S := Finset.min'_mem S hS1
  have hS2 : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  let b := (S.erase a).min' hS2
  have hb_mem := Finset.mem_erase.mp (Finset.min'_mem (S.erase a) hS2)
  refine ⟨(a, b), lt_of_le_of_ne (Finset.min'_le S b hb_mem.2) hb_mem.1.symm, ha, hb_mem.2, ?_⟩
  intro x hx; by_cases hxa : x = a
  · exact Or.inl hxa
  · exact Or.inr (Finset.min'_le (S.erase a) x (Finset.mem_erase.mpr ⟨hxa, hx⟩))

/-- Uniqueness characterization of `twoSmallest`. -/
theorem twoSmallest_unique {ι : Type*} [LinearOrder ι] {S : Finset ι}
    {hcard : 2 ≤ S.card} {a b : ι} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (hmin : ∀ x ∈ S, x = a ∨ b ≤ x) : (twoSmallest S hcard).1 = (a, b) := by
  obtain ⟨⟨a', b'⟩, hab', ha', hb', hmin'⟩ := twoSmallest S hcard
  have ha_eq : a' = a := by
    rcases hmin a' ha' with rfl | hba; · rfl
    rcases hmin' a ha with rfl | hba'; · rfl
    exact (not_lt_of_ge (le_trans (le_of_lt hab') hba') (lt_of_lt_of_le hab hba)).elim
  subst ha_eq
  exact Prod.ext rfl (le_antisymm
    ((hmin' b hb).elim (fun h ↦ (ne_of_lt hab h.symm).elim) id)
    ((hmin b' hb').elim (fun h ↦ (ne_of_lt hab' h.symm).elim) id))

section InvolutionOps

variable {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
  {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}

/-- Existence of a `u`-collision witness equivalent to `¬ cfg.IsUDisjoint`. -/
theorem cfg_hasUCollision_iff {cfg : PairedPathFamily D u v I J heven} :
    ¬ cfg.IsUDisjoint ↔ ∃ (z : V) (a₁ a₂ : SrcIdx r),
      a₁ ≠ a₂ ∧ z ∈ (cfg.walkU a₁).vertices ∧ z ∈ (cfg.walkU a₂).vertices := by
  rw [PairedPathFamily.isUDisjoint_iff, Pairwise]; push Not
  simp only [areVertexDisjoint_iff]; push Not
  exact ⟨fun ⟨a₁, a₂, hne, z, hz1, hz2⟩ ↦ ⟨z, a₁, a₂, hne, hz1, hz2⟩,
    fun ⟨z, a₁, a₂, hne, hz1, hz2⟩ ↦ ⟨a₁, a₂, hne, z, hz1, hz2⟩⟩

/-- Existence of a `v`-collision witness equivalent to `¬ cfg.IsVDisjoint`. -/
theorem cfg_hasVCollision_iff {cfg : PairedPathFamily D u v I J heven} :
    ¬ cfg.IsVDisjoint ↔ ∃ (z : V) (c₁ c₂ : TgtIdx s),
      c₁ ≠ c₂ ∧ z ∈ (cfg.walkV c₁).vertices ∧ z ∈ (cfg.walkV c₂).vertices := by
  rw [PairedPathFamily.isVDisjoint_iff, Pairwise]; push Not
  simp only [areVertexDisjoint_iff]; push Not
  exact ⟨fun ⟨c₁, c₂, hne, z, hz1, hz2⟩ ↦ ⟨z, c₁, c₂, hne, hz1, hz2⟩,
    fun ⟨z, c₁, c₂, hne, hz1, hz2⟩ ↦ ⟨c₁, c₂, hne, z, hz1, hz2⟩⟩

/-- Topologically minimal shared vertex among intersecting `u`-walks. -/
noncomputable def uCollVertex [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    {z : V // (∃ a₁ a₂ : SrcIdx r, a₁ ≠ a₂ ∧ z ∈ (cfg.walkU a₁).vertices ∧
        z ∈ (cfg.walkU a₂).vertices) ∧
      ∀ z' : V, (∃ a₁ a₂ : SrcIdx r, a₁ ≠ a₂ ∧ z' ∈ (cfg.walkU a₁).vertices ∧
        z' ∈ (cfg.walkU a₂).vertices) → @LE.le V ord.toLE z z'} := by
  classical
  let _ := Fintype.ofFinite V; let _ := ord
  let S : Finset V := Finset.univ.filter fun z : V ↦
    ∃ a₁ a₂ : SrcIdx r, a₁ ≠ a₂ ∧ z ∈ (cfg.walkU a₁).vertices ∧ z ∈ (cfg.walkU a₂).vertices
  have hS : S.Nonempty := by
    obtain ⟨z, a₁, a₂, hne, h1, h2⟩ := cfg_hasUCollision_iff.mp hnot
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, a₂, hne, h1, h2⟩⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
    fun z' hz' ↦ Finset.min'_le S z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩)⟩

/-- Lexicographically smallest two `u`-walk indices passing through `uCollVertex`. -/
noncomputable def uCollPair [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    {ab : SrcIdx r × SrcIdx r //
      srcIdxEquivFin r ab.1 < srcIdxEquivFin r ab.2 ∧
      (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU ab.1).vertices ∧
      (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU ab.2).vertices ∧
      ∀ a : SrcIdx r, (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU a).vertices →
        a = ab.1 ∨ srcIdxEquivFin r ab.2 ≤ srcIdxEquivFin r a} := by
  classical
  let z := (uCollVertex ord cfg hnot).1
  let _ : LinearOrder (SrcIdx r) :=
    LinearOrder.lift' (srcIdxEquivFin r) (srcIdxEquivFin r).injective
  let S : Finset (SrcIdx r) := Finset.univ.filter fun a : SrcIdx r ↦ z ∈ (cfg.walkU a).vertices
  have hcard : 2 ≤ S.card := by
    obtain ⟨a₁, a₂, hne, h1, h2⟩ := (uCollVertex ord cfg hnot).2.1
    exact Finset.one_lt_card.mpr ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩
  obtain ⟨⟨a, b⟩, hab, ha, hb, hmin⟩ := twoSmallest S hcard
  exact ⟨(a, b), hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
    fun x hx ↦ hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

/-- Uniqueness characterization of `uCollPair` for cross-module proofs. -/
theorem uCollPair_unique [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    {a b : SrcIdx r} (hab : srcIdxEquivFin r a < srcIdxEquivFin r b)
    (ha : (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU a).vertices)
    (hb : (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU b).vertices)
    (hmin : ∀ x : SrcIdx r, (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU x).vertices →
      x = a ∨ srcIdxEquivFin r b ≤ srcIdxEquivFin r x) :
    (uCollPair ord cfg hnot).1 = (a, b) := by
  let _ : LinearOrder (SrcIdx r) :=
    LinearOrder.lift' (srcIdxEquivFin r) (srcIdxEquivFin r).injective
  let S : Finset (SrcIdx r) := Finset.univ.filter fun x : SrcIdx r ↦
    (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU x).vertices
  exact twoSmallest_unique (S := S)
    (hcard := Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, fun h ↦ hab.ne (congrArg _ h)⟩)
    hab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    (fun x hx ↦ hmin x (Finset.mem_filter.mp hx).2)

/-- Topologically maximal shared vertex among intersecting `v`-walks. -/
noncomputable def vCollVertex [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    {z : V // (∃ c₁ c₂ : TgtIdx s, c₁ ≠ c₂ ∧ z ∈ (cfg.walkV c₁).vertices ∧
        z ∈ (cfg.walkV c₂).vertices) ∧
      ∀ z' : V, (∃ c₁ c₂ : TgtIdx s, c₁ ≠ c₂ ∧ z' ∈ (cfg.walkV c₁).vertices ∧
        z' ∈ (cfg.walkV c₂).vertices) → @LE.le V ord.toLE z' z} := by
  classical
  let _ := Fintype.ofFinite V; let _ := ord
  let S : Finset V := Finset.univ.filter fun z : V ↦
    ∃ c₁ c₂ : TgtIdx s, c₁ ≠ c₂ ∧ z ∈ (cfg.walkV c₁).vertices ∧ z ∈ (cfg.walkV c₂).vertices
  have hS : S.Nonempty := by
    obtain ⟨z, c₁, c₂, hne, h1, h2⟩ := cfg_hasVCollision_iff.mp hnot
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁, c₂, hne, h1, h2⟩⟩
  exact ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2,
    fun z' hz' ↦ Finset.le_max' S z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩)⟩

/-- Reverse-lexicographically smallest two `v`-walk indices passing through `vCollVertex`. -/
noncomputable def vCollPair [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    {cd : TgtIdx s × TgtIdx s //
      tgtIdxRevEquivFin s cd.1 < tgtIdxRevEquivFin s cd.2 ∧
      (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV cd.1).vertices ∧
      (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV cd.2).vertices ∧
      ∀ c : TgtIdx s, (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV c).vertices →
        c = cd.1 ∨ tgtIdxRevEquivFin s cd.2 ≤ tgtIdxRevEquivFin s c} := by
  classical
  let z := (vCollVertex ord cfg hnot).1
  let _ : LinearOrder (TgtIdx s) :=
    LinearOrder.lift' (tgtIdxRevEquivFin s) (tgtIdxRevEquivFin s).injective
  let S : Finset (TgtIdx s) := Finset.univ.filter fun c : TgtIdx s ↦ z ∈ (cfg.walkV c).vertices
  have hcard : 2 ≤ S.card := by
    obtain ⟨c₁, c₂, hne, h1, h2⟩ := (vCollVertex ord cfg hnot).2.1
    exact Finset.one_lt_card.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩
  obtain ⟨⟨c, d⟩, hcd, hc, hd, hmin⟩ := twoSmallest S hcard
  exact ⟨(c, d), hcd, (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hd).2,
    fun x hx ↦ hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

/-- Uniqueness characterization of `vCollPair` for cross-module proofs. -/
theorem vCollPair_unique [Finite V] (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    {c d : TgtIdx s} (hcd : tgtIdxRevEquivFin s c < tgtIdxRevEquivFin s d)
    (hc : (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV c).vertices)
    (hd : (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV d).vertices)
    (hmin : ∀ x : TgtIdx s, (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV x).vertices →
      x = c ∨ tgtIdxRevEquivFin s d ≤ tgtIdxRevEquivFin s x) :
    (vCollPair ord cfg hnot).1 = (c, d) := by
  let _ : LinearOrder (TgtIdx s) :=
    LinearOrder.lift' (tgtIdxRevEquivFin s) (tgtIdxRevEquivFin s).injective
  let S : Finset (TgtIdx s) := Finset.univ.filter fun x : TgtIdx s ↦
    (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV x).vertices
  exact twoSmallest_unique (S := S)
    (hcard := Finset.one_lt_card.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
      d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, fun h ↦ hcd.ne (congrArg _ h)⟩)
    hcd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    (fun x hx ↦ hmin x (Finset.mem_filter.mp hx).2)

/-- By `IsBlockDSeparated`, any two intersecting `u`-walks where one ends in `I` lie in the same
block. -/
theorem uColl_same_block_of_endU_isLeft (hsep : IsBlockDSeparated D u v I J)
    {cfg : PairedPathFamily D u v I J heven} {a b : SrcIdx r} {z : V}
    (ha : z ∈ (cfg.walkU a).vertices) (hb : z ∈ (cfg.walkU b).vertices)
    (hleft : (cfg.endU a).isLeft) : a.1 = b.1 := by
  by_contra hne
  rcases hUa : cfg.endU a with α | c
  · have ht : (cfg.endU b).elim (I b.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) =
        tgtVertex I v ((cfg.endU b).map (fun β : Fin (p b.1) ↦ (⟨b.1, β⟩ : IIdx p)) id) := by
      rcases cfg.endU b with β | d <;> simp
    have hdisj := (isBlockDSeparated_iff.mp hsep).1 a.1 b.1 hne a.2 α b.2
      ((cfg.endU b).map (fun β : Fin (p b.1) ↦ (⟨b.1, β⟩ : IIdx p)) id)
      (castWalk rfl (by simp [hUa]) (cfg.walkU a)) (castWalk rfl ht (cfg.walkU b))
    exact areVertexDisjoint_iff.mp hdisj z
      (by rw [vertices_castWalk]; exact ha) (by rw [vertices_castWalk]; exact hb)
  · simp [hUa] at hleft

/-- By `IsBlockDSeparated`, any two intersecting `v`-walks where one starts in `J` lie in the
same block. -/
theorem vColl_same_block_of_startV_isLeft (hsep : IsBlockDSeparated D u v I J)
    {cfg : PairedPathFamily D u v I J heven} {c d : TgtIdx s} {z : V}
    (hc : z ∈ (cfg.walkV c).vertices) (hd : z ∈ (cfg.walkV d).vertices)
    (hleft : (cfg.startV c).isLeft) : c.1 = d.1 := by
  by_contra hne
  rcases hVc : cfg.startV c with β | a
  · have hs : (cfg.startV d).elim (J d.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) =
        srcVertex u J (Sum.elim (fun γ ↦ .inr ⟨d.1, γ⟩) Sum.inl (cfg.startV d)) := by
      rcases cfg.startV d with γ | b <;> simp
    have hdisj := (isBlockDSeparated_iff.mp hsep).2.1 c.1 d.1 hne β c.2 d.2
      (Sum.elim (fun γ ↦ .inr ⟨d.1, γ⟩) Sum.inl (cfg.startV d))
      (castWalk (by simp [hVc]) rfl (cfg.walkV c)) (castWalk hs rfl (cfg.walkV d))
    exact areVertexDisjoint_iff.mp hdisj z
      (by rw [vertices_castWalk]; exact hc) (by rw [vertices_castWalk]; exact hd)
  · simp [hVc] at hleft

/-- Admissibility is preserved when swapping two `u`-vertices `a, b` under `IsBlockDSeparated`. -/
theorem adm_swapVertices_inl {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π) {a b : SrcIdx r}
    (hdiff : a.1 ≠ b.1 → ∃ c d, uvPaired r s heven π a c ∧ uvPaired r s heven π b d) :
    IsAdmissibleOneFactor r s heven
      (π.swapVertices (pfaffianIdxEquiv r s heven (.inl a))
        (pfaffianIdxEquiv r s heven (.inl b))) := by
  let e := pfaffianIdxEquiv r s heven
  let sw := Equiv.swap (e (.inl a)) (e (.inl b))
  have hsw_inr (c : TgtIdx s) : sw (e (.inr c)) = e (.inr c) :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inr_ne_inl (e.injective h))
      (fun h ↦ Sum.inr_ne_inl (e.injective h))
  have h1 := (isAdmissibleOneFactor_iff.mp hadm).1
  have h2 := (isAdmissibleOneFactor_iff.mp hadm).2
  refine isAdmissibleOneFactor_iff.mpr ⟨fun x₁ x₂ hx ↦ ?_, fun c₁ c₂ hc ↦ ?_⟩
  · have hsw_mem (x : SrcIdx r) : ∃ y : SrcIdx r, sw (e (.inl x)) = e (.inl y) ∧
        (a.1 = b.1 → y.1 = x.1) ∧ (y ≠ x → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      by_cases hxa : x = a
      · subst hxa; exact ⟨b, Equiv.swap_apply_left _ _, fun h ↦ h.symm, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hxb : x = b
        · subst hxb; exact ⟨a, Equiv.swap_apply_right _ _, id, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨x, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxa (Sum.inl.inj (e.injective h)))
            (fun h ↦ hxb (Sum.inl.inj (e.injective h))), fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    obtain ⟨y₁, hy₁, hblk1, hne1⟩ := hsw_mem x₁; obtain ⟨y₂, hy₂, hblk2, hne2⟩ := hsw_mem x₂
    change sw (π (sw (e (.inl x₁)))) = e (.inl x₂) at hx
    rw [hy₁] at hx
    have hπ : π (e (.inl y₁)) = e (.inl y₂) :=
      sw.injective (hx.trans (hy₂ ▸ (Equiv.swap_apply_self (e (.inl a)) (e (.inl b)) _).symm))
    by_cases hblk : a.1 = b.1
    · exact (hblk1 hblk).symm.trans ((h1 y₁ y₂ hπ).trans (hblk2 hblk))
    · obtain ⟨c, d, hac, hbd⟩ := hdiff hblk
      have hbad (y z : SrcIdx r) (hp : π (e (.inl y)) = e (.inl z)) : y ≠ a ∧ y ≠ b :=
        ⟨fun h ↦ Sum.inr_ne_inl (e.injective ((uvPaired_iff.mp hac).symm.trans (h ▸ hp))),
         fun h ↦ Sum.inr_ne_inl (e.injective ((uvPaired_iff.mp hbd).symm.trans (h ▸ hp)))⟩
      have hx1 : y₁ = x₁ := by_contra fun h ↦ by
        obtain ⟨_, hy1b⟩ | ⟨_, hy1a⟩ := hne1 h
        · exact (hbad b y₂ (hy1b ▸ hπ)).2 rfl
        · exact (hbad a y₂ (hy1a ▸ hπ)).1 rfl
      have hx2 : y₂ = x₂ := by_contra fun h ↦ by
        obtain ⟨_, hy2b⟩ | ⟨_, hy2a⟩ := hne2 h
        · exact (hbad b y₁ (hy2b ▸ π.apply_eq_iff.mp hπ)).2 rfl
        · exact (hbad a y₁ (hy2a ▸ π.apply_eq_iff.mp hπ)).1 rfl
      rw [hx1, hx2] at hπ; exact h1 x₁ x₂ hπ
  · change sw (π (sw (e (.inr c₁)))) = e (.inr c₂) at hc
    rw [hsw_inr] at hc
    exact h2 c₁ c₂ (sw.injective (hc.trans (hsw_inr c₂).symm))

/-- Admissibility is preserved when swapping two `v`-vertices `c, d` under `IsBlockDSeparated`. -/
theorem adm_swapVertices_inr {π : Matrix.OneFactor M}
    (hadm : IsAdmissibleOneFactor r s heven π) {c d : TgtIdx s}
    (hdiff : c.1 ≠ d.1 → ∃ a b, uvPaired r s heven π a c ∧ uvPaired r s heven π b d) :
    IsAdmissibleOneFactor r s heven
      (π.swapVertices (pfaffianIdxEquiv r s heven (.inr c))
        (pfaffianIdxEquiv r s heven (.inr d))) := by
  let e := pfaffianIdxEquiv r s heven
  let sw := Equiv.swap (e (.inr c)) (e (.inr d))
  have hsw_inl (a : SrcIdx r) : sw (e (.inl a)) = e (.inl a) :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inl_ne_inr (e.injective h))
      (fun h ↦ Sum.inl_ne_inr (e.injective h))
  have h1 := (isAdmissibleOneFactor_iff.mp hadm).1
  have h2 := (isAdmissibleOneFactor_iff.mp hadm).2
  refine isAdmissibleOneFactor_iff.mpr ⟨fun a₁ a₂ ha ↦ ?_, fun x₁ x₂ hx ↦ ?_⟩
  · change sw (π (sw (e (.inl a₁)))) = e (.inl a₂) at ha
    rw [hsw_inl] at ha
    exact h1 a₁ a₂ (sw.injective (ha.trans (hsw_inl a₂).symm))
  · have hsw_mem (x : TgtIdx s) : ∃ y : TgtIdx s, sw (e (.inr x)) = e (.inr y) ∧
        (c.1 = d.1 → y.1 = x.1) ∧ (y ≠ x → (x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
      by_cases hxc : x = c
      · subst hxc; exact ⟨d, Equiv.swap_apply_left _ _, fun h ↦ h.symm, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hxd : x = d
        · subst hxd; exact ⟨c, Equiv.swap_apply_right _ _, id, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨x, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxc (Sum.inr.inj (e.injective h)))
            (fun h ↦ hxd (Sum.inr.inj (e.injective h))), fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    obtain ⟨y₁, hy₁, hblk1, hne1⟩ := hsw_mem x₁; obtain ⟨y₂, hy₂, hblk2, hne2⟩ := hsw_mem x₂
    change sw (π (sw (e (.inr x₁)))) = e (.inr x₂) at hx
    rw [hy₁] at hx
    have hπ : π (e (.inr y₁)) = e (.inr y₂) :=
      sw.injective (hx.trans (hy₂ ▸ (Equiv.swap_apply_self (e (.inr c)) (e (.inr d)) _).symm))
    by_cases hblk : c.1 = d.1
    · exact (hblk1 hblk).symm.trans ((h2 y₁ y₂ hπ).trans (hblk2 hblk))
    · obtain ⟨a, b, hac, hbd⟩ := hdiff hblk
      have hbad (y z : TgtIdx s) (hp : π (e (.inr y)) = e (.inr z)) : y ≠ c ∧ y ≠ d :=
        ⟨fun h ↦ Sum.inl_ne_inr (e.injective ((π.apply_eq_iff.mp (uvPaired_iff.mp hac)).symm.trans
          (h ▸ hp))),
         fun h ↦ Sum.inl_ne_inr (e.injective ((π.apply_eq_iff.mp (uvPaired_iff.mp hbd)).symm.trans
          (h ▸ hp)))⟩
      have hx1 : y₁ = x₁ := by_contra fun h ↦ by
        obtain ⟨_, hy1d⟩ | ⟨_, hy1c⟩ := hne1 h
        · exact (hbad d y₂ (hy1d ▸ hπ)).2 rfl
        · exact (hbad c y₂ (hy1c ▸ hπ)).1 rfl
      have hx2 : y₂ = x₂ := by_contra fun h ↦ by
        obtain ⟨_, hy2d⟩ | ⟨_, hy2c⟩ := hne2 h
        · exact (hbad d y₁ (hy2d ▸ π.apply_eq_iff.mp hπ)).2 rfl
        · exact (hbad c y₁ (hy2c ▸ π.apply_eq_iff.mp hπ)).1 rfl
      rw [hx1, hx2] at hπ; exact h2 x₁ x₂ hπ

/-- Transport a dependent sum `Fin (p k₁) ⊕ β` to `Fin (p k₂) ⊕ β` when `k₁ = k₂` or `¬ isLeft`. -/
@[expose] def swapIdxSum {κ : Type*} {p : κ → ℕ} {β : Type*} {k₁ k₂ : κ}
    (t : Fin (p k₁) ⊕ β) (ht : k₁ = k₂ ∨ ¬ t.isLeft) : Fin (p k₂) ⊕ β :=
  Sum.casesOn (motive := fun s ↦ (k₁ = k₂ ∨ ¬ s.isLeft) → Fin (p k₂) ⊕ β) t
    (fun α h ↦ .inl (Fin.cast (congrArg p (h.elim id fun h' ↦ (h' rfl).elim)) α))
    (fun y _ ↦ .inr y) ht

@[simp] theorem swapIdxSum_inl {κ : Type*} {p : κ → ℕ} {β : Type*} {k₁ k₂ : κ}
    (α : Fin (p k₁)) (ht : k₁ = k₂ ∨ ¬ (Sum.inl α : Fin (p k₁) ⊕ β).isLeft) :
    swapIdxSum (.inl α : Fin (p k₁) ⊕ β) ht =
      .inl (Fin.cast (congrArg p (ht.elim id fun h' ↦ (h' rfl).elim)) α) := rfl

@[simp] theorem swapIdxSum_inr {κ : Type*} {p : κ → ℕ} {β : Type*} {k₁ k₂ : κ}
    (y : β) (ht : k₁ = k₂ ∨ ¬ (Sum.inr y : Fin (p k₁) ⊕ β).isLeft) :
    swapIdxSum (.inr y : Fin (p k₁) ⊕ β) ht = .inr y := rfl

@[simp] theorem swapIdxSum_eq_inr_iff {κ : Type*} {p : κ → ℕ} {β : Type*} {k₁ k₂ : κ}
    (t : Fin (p k₁) ⊕ β) (ht : k₁ = k₂ ∨ ¬ t.isLeft) (y : β) :
    swapIdxSum t ht = .inr y ↔ t = .inr y := by
  rcases t with α | y' <;> simp [swapIdxSum]

theorem elim_swapIdxSum {κ : Type*} {p : κ → ℕ} {β V : Type*} {k₁ k₂ : κ}
    (I : ∀ k, Fin (p k) → V) (g : β → V)
    (t : Fin (p k₁) ⊕ β) (ht : k₁ = k₂ ∨ ¬ t.isLeft) :
    (swapIdxSum t ht).elim (I k₂) g = t.elim (I k₁) g := by
  rcases t with α | y'
  · have hk : k₁ = k₂ := ht.elim id fun h' ↦ (h' rfl).elim
    subst hk; rfl
  · rfl

theorem swapIdxSum_swapIdxSum {κ : Type*} {p : κ → ℕ} {β : Type*} {k₁ k₂ : κ}
    (t : Fin (p k₁) ⊕ β) (ht1 : k₁ = k₂ ∨ ¬ t.isLeft)
    (ht2 : k₂ = k₁ ∨ ¬ (swapIdxSum t ht1).isLeft) :
    swapIdxSum (swapIdxSum t ht1) ht2 = t := by
  rcases t with α | y'
  · have hk : k₁ = k₂ := ht1.elim id fun h' ↦ (h' rfl).elim
    subst hk; rfl
  · rfl

theorem swapU_endU_cond [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (x : SrcIdx r) :
    let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
    (Equiv.swap a b x).1 = x.1 ∨ ¬ (cfg.endU (Equiv.swap a b x)).isLeft := by
  dsimp only
  let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
  have hza := (uCollPair ord cfg hnot).2.2.1; have hzb := (uCollPair ord cfg hnot).2.2.2.1
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left]
    rcases hUb : cfg.endU b with β | c
    · exact Or.inl (uColl_same_block_of_endU_isLeft hsep (a := b) (b := a) hzb hza
        (by rw [hUb]; rfl))
    · exact Or.inr (by simp)
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right]
      rcases hUa : cfg.endU a with α | c
      · exact Or.inl (uColl_same_block_of_endU_isLeft hsep (a := a) (b := b) hza hzb
          (by rw [hUa]; rfl))
      · exact Or.inr (by simp)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact Or.inl rfl

theorem swapV_startV_cond [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (x : TgtIdx s) :
    let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
    (Equiv.swap c d x).1 = x.1 ∨ ¬ (cfg.startV (Equiv.swap c d x)).isLeft := by
  dsimp only
  let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
  have hzc := (vCollPair ord cfg hnot).2.2.1; have hzd := (vCollPair ord cfg hnot).2.2.2.1
  by_cases hxc : x = c
  · subst hxc; rw [Equiv.swap_apply_left]
    rcases hVd : cfg.startV d with β | a
    · exact Or.inl (vColl_same_block_of_startV_isLeft hsep (c := d) (d := c) hzd hzc
        (by rw [hVd]; rfl))
    · exact Or.inr (by simp)
  · by_cases hxd : x = d
    · subst hxd; rw [Equiv.swap_apply_right]
      rcases hVc : cfg.startV c with α | a
      · exact Or.inl (vColl_same_block_of_startV_isLeft hsep (c := c) (d := d) hzc hzd
          (by rw [hVc]; rfl))
      · exact Or.inr (by simp)
    · rw [Equiv.swap_apply_of_ne_of_ne hxc hxd]; exact Or.inl rfl

/-- Spliced `u`-walk definition used in Stage 1 (`swapUTails`). -/
noncomputable def swapUTails_walkU [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (x : SrcIdx r) :
    let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
    let endU' : ∀ y : SrcIdx r, Fin (p y.1) ⊕ TgtIdx s := fun y ↦
      swapIdxSum (cfg.endU (Equiv.swap a b y)) (swapU_endU_cond hsep ord cfg hnot y)
    _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2)
      ((endU' x).elim (I x.1) fun c : TgtIdx s ↦ v c.1 c.2) :=
  let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
  let hza := (uCollPair ord cfg hnot).2.2.1; let hzb := (uCollPair ord cfg hnot).2.2.2.1
  have htarget : _ :=
    elim_swapIdxSum I (fun c : TgtIdx s ↦ v c.1 c.2) _ (swapU_endU_cond hsep ord cfg hnot x)
  if hxa : x = a then
    castWalk (congrArg (fun x₀ ↦ u x₀.1 x₀.2) hxa.symm)
      (htarget.trans (by rw [hxa, Equiv.swap_apply_left])).symm
      (spliceWalk (cfg.walkU a) (cfg.walkU b) hza hzb)
  else if hxb : x = b then
    castWalk (congrArg (fun x₀ ↦ u x₀.1 x₀.2) hxb.symm)
      (htarget.trans (by rw [hxb, Equiv.swap_apply_right])).symm
      (spliceWalk (cfg.walkU b) (cfg.walkU a) hzb hza)
  else
    castWalk rfl
      (htarget.trans (by rw [Equiv.swap_apply_of_ne_of_ne hxa hxb])).symm (cfg.walkU x)

/-- Spliced `v`-walk definition used in Stage 2 (`swapVPrefixes`). -/
noncomputable def swapVPrefixes_walkV [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (x : TgtIdx s) :
    let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
    let startV' : ∀ y : TgtIdx s, Fin (q y.1) ⊕ SrcIdx r := fun y ↦
      swapIdxSum (cfg.startV (Equiv.swap c d y)) (swapV_startV_cond hsep ord cfg hnot y)
    _root_.TauCeti.ArrowWalk D.AdjHom
      ((startV' x).elim (J x.1) fun a : SrcIdx r ↦ u a.1 a.2) (v x.1 x.2) :=
  let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
  let hzc := (vCollPair ord cfg hnot).2.2.1; let hzd := (vCollPair ord cfg hnot).2.2.2.1
  have hsource : _ :=
    elim_swapIdxSum J (fun a : SrcIdx r ↦ u a.1 a.2) _ (swapV_startV_cond hsep ord cfg hnot x)
  if hxc : x = c then
    castWalk (hsource.trans (by rw [hxc, Equiv.swap_apply_left])).symm
      (congrArg (fun x₀ ↦ v x₀.1 x₀.2) hxc.symm)
      (spliceWalk (cfg.walkV d) (cfg.walkV c) hzd hzc)
  else if hxd : x = d then
    castWalk (hsource.trans (by rw [hxd, Equiv.swap_apply_right])).symm
      (congrArg (fun x₀ ↦ v x₀.1 x₀.2) hxd.symm)
      (spliceWalk (cfg.walkV c) (cfg.walkV d) hzc hzd)
  else
    castWalk (hsource.trans (by rw [Equiv.swap_apply_of_ne_of_ne hxc hxd])).symm rfl (cfg.walkV x)

/-- Stage 1 involution map: splices the two smallest-indexed `u`-walks at `uCollVertex` and
conjugates `cfg.π` by swapping those two `u`-indices. -/
noncomputable def swapUTails [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    PairedPathFamily D u v I J heven := by
  classical
  let e := pfaffianIdxEquiv r s heven
  let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
  have hza := (uCollPair ord cfg hnot).2.2.1; have hzb := (uCollPair ord cfg hnot).2.2.2.1
  let π' := cfg.π.swapVertices (e (.inl a)) (e (.inl b))
  have hadm' : IsAdmissibleOneFactor r s heven π' := by
    refine adm_swapVertices_inl cfg.adm fun hblk ↦ ?_
    rcases hUa : cfg.endU a with _ | c
    · exact (hblk (uColl_same_block_of_endU_isLeft hsep hza hzb (by simp [hUa]))).elim
    rcases hUb : cfg.endU b with _ | d
    · exact (hblk (uColl_same_block_of_endU_isLeft hsep hzb hza
        (by change (cfg.endU b).isLeft; simp [hUb])).symm).elim
    exact ⟨c, d, (cfg.endU_inr_iff a c).mp hUa, (cfg.endU_inr_iff b d).mp hUb⟩
  let endU' : ∀ x : SrcIdx r, Fin (p x.1) ⊕ TgtIdx s := fun x ↦
    swapIdxSum (cfg.endU (Equiv.swap a b x)) (swapU_endU_cond hsep ord cfg hnot x)
  let startV' : ∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r := fun c ↦
    (cfg.startV c).map id (Equiv.swap a b)
  have huv_iff (x : SrcIdx r) (c : TgtIdx s) :
      uvPaired r s heven π' x c ↔ uvPaired r s heven cfg.π (Equiv.swap a b x) c := by
    have hsw : Equiv.swap (e (.inl a)) (e (.inl b)) (e (.inl x)) = e (.inl (Equiv.swap a b x)) := by
      by_cases h1 : x = a; · subst h1; simp
      by_cases h2 : x = b; · subst h2; simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (Sum.inl.inj (e.injective h))) (fun h ↦ h2 (Sum.inl.inj (e.injective h)))]
    rw [uvPaired_iff, uvPaired_iff]
    change Equiv.swap (e (.inl a)) (e (.inl b))
      (cfg.π (Equiv.swap (e (.inl a)) (e (.inl b)) (e (.inl x)))) = e (.inr c) ↔
      cfg.π (e (.inl (Equiv.swap a b x))) = e (.inr c)
    rw [hsw]
    have hfix : Equiv.swap (e (.inl a)) (e (.inl b)) (e (.inr c)) = e (.inr c) :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inr_ne_inl (e.injective h))
        (fun h ↦ Sum.inr_ne_inl (e.injective h))
    exact ⟨fun h ↦ (Equiv.swap _ _).injective (h.trans hfix.symm), fun h ↦ by rw [h, hfix]⟩
  have heU_inr (x : SrcIdx r) (c : TgtIdx s) : endU' x = .inr c ↔ uvPaired r s heven π' x c := by
    rw [huv_iff, ← cfg.endU_inr_iff]; exact swapIdxSum_eq_inr_iff _ _ _
  have hsV_inr (c : TgtIdx s) (x : SrcIdx r) : startV' c = .inr x ↔ uvPaired r s heven π' x c := by
    rw [huv_iff, ← cfg.startV_inr_iff]; dsimp only [startV']
    rcases cfg.startV c with β | y
    · simp
    · simp only [Sum.map_inr, Sum.inr.injEq]
      exact ⟨fun h ↦ h ▸ (Equiv.swap_apply_self a b y).symm,
        fun h ↦ h ▸ Equiv.swap_apply_self a b x⟩
  let walkU' := swapUTails_walkU hsep ord cfg hnot
  let walkV' : ∀ c : TgtIdx s,
      _root_.TauCeti.ArrowWalk D.AdjHom ((startV' c).elim (J c.1) fun x ↦ u x.1 x.2) (v c.1 c.2) :=
    fun c ↦
      Sum.casesOn (motive := fun t ↦ cfg.startV c = t →
          _root_.TauCeti.ArrowWalk D.AdjHom
            ((t.map id (Equiv.swap a b)).elim (J c.1) fun x ↦ u x.1 x.2) (v c.1 c.2))
        (cfg.startV c)
        (fun β hc ↦ castWalk (by simp [hc]) rfl (cfg.walkV c))
        (fun y hc ↦ castWalk rfl
          (by have h := (heU_inr (Equiv.swap a b y) c).mpr
                ((hsV_inr c (Equiv.swap a b y)).mp (by simp [startV', hc]))
              dsimp only [endU', a, b] at h
              dsimp only
              rw [h]; rfl)
          (walkU' (Equiv.swap a b y)))
        rfl
  refine ⟨π', hadm', endU', startV', heU_inr, hsV_inr, walkU', walkV', fun x c hxc ↦ ?_⟩
  have hc : cfg.startV c = .inr (Equiv.swap a b x) :=
    (cfg.startV_inr_iff c _).mpr ((huv_iff x c).mp hxc)
  dsimp only [walkV']
  have haux : ∀ (t : Fin (q c.1) ⊕ SrcIdx r) (ht : cfg.startV c = t),
      t = .inr (Equiv.swap a b x) →
      HEq (walkU' x) (Sum.casesOn (motive := fun t ↦ cfg.startV c = t →
        _root_.TauCeti.ArrowWalk D.AdjHom
          ((t.map id (Equiv.swap a b)).elim (J c.1) fun x ↦ u x.1 x.2) (v c.1 c.2))
        t (fun β hc' ↦ castWalk (by simp [hc']) rfl (cfg.walkV c))
        (fun y hc' ↦ castWalk rfl
          (by have h := (heU_inr (Equiv.swap a b y) c).mpr
                ((hsV_inr c (Equiv.swap a b y)).mp (by simp [startV', hc']))
              dsimp only [endU', a, b] at h
              dsimp only
              rw [h]; rfl)
          (walkU' (Equiv.swap a b y))) ht) := by
    rintro (β | y) ht hty; · exact absurd hty Sum.inl_ne_inr
    · have hy : Equiv.swap a b y = x := by rw [Sum.inr.inj hty, Equiv.swap_apply_self]
      subst hy; exact (heq_castWalk _ _ _).symm
  exact haux (cfg.startV c) rfl hc

/-- Stage 2 involution map: splices the two reverse-lexicographically smallest `v`-walks at
`vCollVertex` and conjugates `cfg.π` by swapping those two `v`-indices. -/
noncomputable def swapVPrefixes [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    PairedPathFamily D u v I J heven := by
  classical
  let e := pfaffianIdxEquiv r s heven
  let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
  have hzc := (vCollPair ord cfg hnot).2.2.1; have hzd := (vCollPair ord cfg hnot).2.2.2.1
  let π' := cfg.π.swapVertices (e (.inr c)) (e (.inr d))
  have hadm' : IsAdmissibleOneFactor r s heven π' := by
    refine adm_swapVertices_inr cfg.adm fun hblk ↦ ?_
    rcases hVc : cfg.startV c with _ | a
    · exact (hblk (vColl_same_block_of_startV_isLeft hsep hzc hzd (by simp [hVc]))).elim
    rcases hVd : cfg.startV d with _ | b
    · exact (hblk (vColl_same_block_of_startV_isLeft hsep hzd hzc
        (by change (cfg.startV d).isLeft; simp [hVd])).symm).elim
    exact ⟨a, b, (cfg.startV_inr_iff c a).mp hVc, (cfg.startV_inr_iff d b).mp hVd⟩
  let startV' : ∀ x : TgtIdx s, Fin (q x.1) ⊕ SrcIdx r := fun x ↦
    swapIdxSum (cfg.startV (Equiv.swap c d x)) (swapV_startV_cond hsep ord cfg hnot x)
  let endU' : ∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s := fun a ↦
    (cfg.endU a).map id (Equiv.swap c d)
  have huv_iff (a : SrcIdx r) (x : TgtIdx s) :
      uvPaired r s heven π' a x ↔ uvPaired r s heven cfg.π a (Equiv.swap c d x) := by
    have hsw : Equiv.swap (e (.inr c)) (e (.inr d)) (e (.inr x)) = e (.inr (Equiv.swap c d x)) := by
      by_cases h1 : x = c; · subst h1; simp
      by_cases h2 : x = d; · subst h2; simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (Sum.inr.inj (e.injective h))) (fun h ↦ h2 (Sum.inr.inj (e.injective h)))]
    have hfix : Equiv.swap (e (.inr c)) (e (.inr d)) (e (.inl a)) = e (.inl a) :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inl_ne_inr (e.injective h))
        (fun h ↦ Sum.inl_ne_inr (e.injective h))
    rw [uvPaired_iff, uvPaired_iff]
    change Equiv.swap (e (.inr c)) (e (.inr d))
      (cfg.π (Equiv.swap (e (.inr c)) (e (.inr d)) (e (.inl a)))) = e (.inr x) ↔
      cfg.π (e (.inl a)) = e (.inr (Equiv.swap c d x))
    rw [hfix]
    exact ⟨fun h ↦ by
        have h1 := congrArg (Equiv.swap (e (.inr c)) (e (.inr d))) h
        rwa [Equiv.swap_apply_self, hsw] at h1,
      fun h ↦ by rw [h, ← hsw, Equiv.swap_apply_self]⟩
  have heU_inr (a : SrcIdx r) (x : TgtIdx s) : endU' a = .inr x ↔ uvPaired r s heven π' a x := by
    rw [huv_iff, ← cfg.endU_inr_iff]; dsimp only [endU']
    rcases cfg.endU a with α | y
    · simp
    · simp only [Sum.map_inr, Sum.inr.injEq]
      exact ⟨fun h ↦ h ▸ (Equiv.swap_apply_self c d y).symm,
        fun h ↦ h ▸ Equiv.swap_apply_self c d x⟩
  have hsV_inr (x : TgtIdx s) (a : SrcIdx r) : startV' x = .inr a ↔ uvPaired r s heven π' a x := by
    rw [huv_iff, ← cfg.startV_inr_iff]; exact swapIdxSum_eq_inr_iff _ _ _
  let walkV' := swapVPrefixes_walkV hsep ord cfg hnot
  let walkU' : ∀ a : SrcIdx r,
      _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2) ((endU' a).elim (I a.1) fun x ↦ v x.1 x.2) :=
    fun a ↦
      Sum.casesOn (motive := fun t ↦ cfg.endU a = t →
          _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2)
            ((t.map id (Equiv.swap c d)).elim (I a.1) fun x ↦ v x.1 x.2))
        (cfg.endU a)
        (fun α ha ↦ castWalk rfl (by simp [ha]) (cfg.walkU a))
        (fun y ha ↦ castWalk
          (by have h := (hsV_inr (Equiv.swap c d y) a).mpr
                ((heU_inr a (Equiv.swap c d y)).mp (by simp [endU', ha]))
              dsimp only [startV', c, d] at h
              dsimp only
              rw [h]; rfl)
          rfl (walkV' (Equiv.swap c d y)))
        rfl
  refine ⟨π', hadm', endU', startV', heU_inr, hsV_inr, walkU', walkV', fun a x hax ↦ ?_⟩
  have ha : cfg.endU a = .inr (Equiv.swap c d x) :=
    (cfg.endU_inr_iff a _).mpr ((huv_iff a x).mp hax)
  dsimp only [walkU']
  have haux : ∀ (t : Fin (p a.1) ⊕ TgtIdx s) (ht : cfg.endU a = t),
      t = .inr (Equiv.swap c d x) →
      HEq (Sum.casesOn (motive := fun t ↦ cfg.endU a = t →
        _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2)
          ((t.map id (Equiv.swap c d)).elim (I a.1) fun x ↦ v x.1 x.2))
        t (fun α ha' ↦ castWalk rfl (by simp [ha']) (cfg.walkU a))
        (fun y ha' ↦ castWalk
          (by have h := (hsV_inr (Equiv.swap c d y) a).mpr
                ((heU_inr a (Equiv.swap c d y)).mp (by simp [endU', ha']))
              dsimp only [startV', c, d] at h
              dsimp only
              rw [h]; rfl)
          rfl (walkV' (Equiv.swap c d y))) ht) (walkV' x) := by
    rintro (α | y) ht hty; · exact absurd hty Sum.inl_ne_inr
    · have hy : Equiv.swap c d y = x := by rw [Sum.inr.inj hty, Equiv.swap_apply_self]
      subst hy; exact heq_castWalk _ _ _
  exact haux (cfg.endU a) rfl ha

@[simp] theorem swapUTails_π [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    (swapUTails hsep ord cfg hnot).π =
      cfg.π.swapVertices (pfaffianIdxEquiv r s heven (.inl (uCollPair ord cfg hnot).1.1))
        (pfaffianIdxEquiv r s heven (.inl (uCollPair ord cfg hnot).1.2)) := by
  dsimp [swapUTails]

@[simp] theorem swapUTails_startV [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (c : TgtIdx s) :
    (swapUTails hsep ord cfg hnot).startV c =
      (cfg.startV c).map id (Equiv.swap (uCollPair ord cfg hnot).1.1
        (uCollPair ord cfg hnot).1.2) := by
  dsimp [swapUTails]

theorem swapUTails_endU [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (x : SrcIdx r) :
    (swapUTails hsep ord cfg hnot).endU x =
      swapIdxSum (cfg.endU (Equiv.swap (uCollPair ord cfg hnot).1.1
        (uCollPair ord cfg hnot).1.2 x)) (swapU_endU_cond hsep ord cfg hnot x) := by
  dsimp [swapUTails]

theorem swapUTails_walkU_eq [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (x : SrcIdx r) :
    HEq ((swapUTails hsep ord cfg hnot).walkU x) (swapUTails_walkU hsep ord cfg hnot x) := by
  dsimp [swapUTails]; rfl

@[simp] theorem swapVPrefixes_π [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    (swapVPrefixes hsep ord cfg hnot).π =
      cfg.π.swapVertices (pfaffianIdxEquiv r s heven (.inr (vCollPair ord cfg hnot).1.1))
        (pfaffianIdxEquiv r s heven (.inr (vCollPair ord cfg hnot).1.2)) := by
  dsimp [swapVPrefixes]

@[simp] theorem swapVPrefixes_endU [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (a : SrcIdx r) :
    (swapVPrefixes hsep ord cfg hnot).endU a =
      (cfg.endU a).map id (Equiv.swap (vCollPair ord cfg hnot).1.1
        (vCollPair ord cfg hnot).1.2) := by
  dsimp [swapVPrefixes]

theorem swapVPrefixes_startV [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (x : TgtIdx s) :
    (swapVPrefixes hsep ord cfg hnot).startV x =
      swapIdxSum (cfg.startV (Equiv.swap (vCollPair ord cfg hnot).1.1
        (vCollPair ord cfg hnot).1.2 x)) (swapV_startV_cond hsep ord cfg hnot x) := by
  dsimp [swapVPrefixes]

theorem swapVPrefixes_walkV_eq [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (x : TgtIdx s) :
    HEq ((swapVPrefixes hsep ord cfg hnot).walkV x) (swapVPrefixes_walkV hsep ord cfg hnot x) := by
  dsimp [swapVPrefixes]; rfl

theorem swapUTails_walkU_heq_left [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    HEq ((swapUTails hsep ord cfg hnot).walkU (uCollPair ord cfg hnot).1.1)
      (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.1)
        (cfg.walkU (uCollPair ord cfg hnot).1.2)
        (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1) := by
  refine (swapUTails_walkU_eq hsep ord cfg hnot _).trans ?_
  dsimp only [swapUTails_walkU]
  simp only [↓reduceDIte]; exact heq_castWalk _ _ _

theorem swapUTails_walkU_heq_right [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    HEq ((swapUTails hsep ord cfg hnot).walkU (uCollPair ord cfg hnot).1.2)
      (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.2)
        (cfg.walkU (uCollPair ord cfg hnot).1.1)
        (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1) := by
  have hne : (uCollPair ord cfg hnot).1.2 ≠ (uCollPair ord cfg hnot).1.1 :=
    fun h ↦ (uCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  refine (swapUTails_walkU_eq hsep ord cfg hnot _).trans ?_
  dsimp only [swapUTails_walkU]
  simp only [hne, ↓reduceDIte]; exact heq_castWalk _ _ _

theorem swapUTails_walkU_heq_of_ne [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    {x : SrcIdx r} (hxa : x ≠ (uCollPair ord cfg hnot).1.1)
    (hxb : x ≠ (uCollPair ord cfg hnot).1.2) :
    HEq ((swapUTails hsep ord cfg hnot).walkU x) (cfg.walkU x) := by
  refine (swapUTails_walkU_eq hsep ord cfg hnot x).trans ?_
  dsimp only [swapUTails_walkU]
  simp only [hxa, hxb, ↓reduceDIte]; exact heq_castWalk _ _ _

theorem swapVPrefixes_walkV_heq_left [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    HEq ((swapVPrefixes hsep ord cfg hnot).walkV (vCollPair ord cfg hnot).1.1)
      (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
        (cfg.walkV (vCollPair ord cfg hnot).1.1)
        (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1) := by
  refine (swapVPrefixes_walkV_eq hsep ord cfg hnot _).trans ?_
  dsimp only [swapVPrefixes_walkV]
  simp only [↓reduceDIte]; exact heq_castWalk _ _ _

theorem swapVPrefixes_walkV_heq_right [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    HEq ((swapVPrefixes hsep ord cfg hnot).walkV (vCollPair ord cfg hnot).1.2)
      (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
        (cfg.walkV (vCollPair ord cfg hnot).1.2)
        (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1) := by
  have hne : (vCollPair ord cfg hnot).1.2 ≠ (vCollPair ord cfg hnot).1.1 :=
    fun h ↦ (vCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  refine (swapVPrefixes_walkV_eq hsep ord cfg hnot _).trans ?_
  dsimp only [swapVPrefixes_walkV]
  simp only [hne, ↓reduceDIte]; exact heq_castWalk _ _ _

theorem swapVPrefixes_walkV_heq_of_ne [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    {x : TgtIdx s} (hxc : x ≠ (vCollPair ord cfg hnot).1.1)
    (hxd : x ≠ (vCollPair ord cfg hnot).1.2) :
    HEq ((swapVPrefixes hsep ord cfg hnot).walkV x) (cfg.walkV x) := by
  refine (swapVPrefixes_walkV_eq hsep ord cfg hnot x).trans ?_
  dsimp only [swapVPrefixes_walkV]
  simp only [hxc, hxd, ↓reduceDIte]; exact heq_castWalk _ _ _

theorem vertices_swapUTails_apply [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    (x : SrcIdx r) :
    let ab := (uCollPair ord cfg hnot).1
    let hza := (uCollPair ord cfg hnot).2.2.1
    let hzb := (uCollPair ord cfg hnot).2.2.2.1
    ((swapUTails hsep ord cfg hnot).walkU x).vertices =
      if x = ab.1 then (spliceWalk (cfg.walkU ab.1) (cfg.walkU ab.2) hza hzb).vertices
      else if x = ab.2 then (spliceWalk (cfg.walkU ab.2) (cfg.walkU ab.1) hzb hza).vertices
      else (cfg.walkU x).vertices := by
  have hne : (uCollPair ord cfg hnot).1.2 ≠ (uCollPair ord cfg hnot).1.1 :=
    fun h ↦ (uCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  have hcast : ∀ {t₁ t₂ : V} (ht : t₁ = t₂)
      (p : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₁)
      (q : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₂),
      HEq p q → p.vertices = q.vertices := by
    rintro t₁ _ rfl p q h; rw [eq_of_heq h]
  rw [hcast (by rw [swapUTails_endU]) _ _ (swapUTails_walkU_eq hsep ord cfg hnot x)]
  dsimp only [swapUTails_walkU]
  by_cases hxa : x = (uCollPair ord cfg hnot).1.1
  · simp [hxa]
  · by_cases hxb : x = (uCollPair ord cfg hnot).1.2
    · simp [hxb, hne]
    · simp [hxa, hxb]

theorem pathWeight_swapUTails_apply [Finite V] {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) (x : SrcIdx r) :
    let ab := (uCollPair ord cfg hnot).1
    let hza := (uCollPair ord cfg hnot).2.2.1
    let hzb := (uCollPair ord cfg hnot).2.2.2.1
    pathWeight w ((swapUTails hsep ord cfg hnot).walkU x) =
      if x = ab.1 then pathWeight w (spliceWalk (cfg.walkU ab.1) (cfg.walkU ab.2) hza hzb)
      else if x = ab.2 then pathWeight w (spliceWalk (cfg.walkU ab.2) (cfg.walkU ab.1) hzb hza)
      else pathWeight w (cfg.walkU x) := by
  have hne : (uCollPair ord cfg hnot).1.2 ≠ (uCollPair ord cfg hnot).1.1 :=
    fun h ↦ (uCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  have hcast : ∀ {t₁ t₂ : V} (ht : t₁ = t₂)
      (p : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₁)
      (q : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₂),
      HEq p q → pathWeight w p = pathWeight w q := by
    rintro t₁ _ rfl p q h; rw [eq_of_heq h]
  rw [hcast (by rw [swapUTails_endU]) _ _ (swapUTails_walkU_eq hsep ord cfg hnot x)]
  dsimp only [swapUTails_walkU]
  by_cases hxa : x = (uCollPair ord cfg hnot).1.1
  · simp [hxa]
  · by_cases hxb : x = (uCollPair ord cfg hnot).1.2
    · simp [hxb, hne]
    · simp [hxa, hxb]

theorem swapUTails_walkV_heq_of_inl [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint)
    {c : TgtIdx s} {β : Fin (q c.1)} (hVc : cfg.startV c = .inl β) :
    HEq ((swapUTails hsep ord cfg hnot).walkV c) (cfg.walkV c) := by
  dsimp only [swapUTails]
  have aux : ∀ (t : Fin (q c.1) ⊕ SrcIdx r) (ht : cfg.startV c = t), t = .inl β →
      ∀ (f : ∀ (val : Fin (q c.1)), cfg.startV c = .inl val →
          _root_.TauCeti.ArrowWalk D.AdjHom
            (((.inl val : Fin (q c.1) ⊕ SrcIdx r).map id
              (Equiv.swap (uCollPair ord cfg hnot).1.1 (uCollPair ord cfg hnot).1.2)).elim
              (J c.1) fun x : SrcIdx r ↦ u x.1 x.2) (v c.1 c.2))
        (g : ∀ (val : SrcIdx r), cfg.startV c = .inr val →
          _root_.TauCeti.ArrowWalk D.AdjHom
            (((.inr val : Fin (q c.1) ⊕ SrcIdx r).map id
              (Equiv.swap (uCollPair ord cfg hnot).1.1 (uCollPair ord cfg hnot).1.2)).elim
              (J c.1) fun x : SrcIdx r ↦ u x.1 x.2) (v c.1 c.2)),
      (∀ val ht', HEq (f val ht') (cfg.walkV c)) →
      HEq (Sum.casesOn (motive := fun t₀ ↦ cfg.startV c = t₀ →
        _root_.TauCeti.ArrowWalk D.AdjHom
          ((t₀.map id (Equiv.swap (uCollPair ord cfg hnot).1.1
            (uCollPair ord cfg hnot).1.2)).elim (J c.1) fun x : SrcIdx r ↦ u x.1 x.2)
          (v c.1 c.2)) t f g ht) (cfg.walkV c) := by
    rintro (β₁ | y₁) ht hβ f g hf
    · exact hf β₁ ht
    · exact absurd hβ Sum.inr_ne_inl
  exact aux (cfg.startV c) rfl hVc _ _ fun _ _ ↦ heq_castWalk _ _ _

theorem weight_swapUTails [Finite V] {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    (swapUTails hsep ord cfg hnot).weight w = cfg.weight w := by
  classical
  rw [PairedPathFamily.weight_def, PairedPathFamily.weight_def]
  let a := (uCollPair ord cfg hnot).1.1
  let b := (uCollPair ord cfg hnot).1.2
  have hab_ne : a ≠ b := fun h ↦ (uCollPair ord cfg hnot).2.1.ne (congrArg _ h)
  have hU : (∏ x : SrcIdx r, pathWeight w ((swapUTails hsep ord cfg hnot).walkU x)) =
      ∏ x : SrcIdx r, pathWeight w (cfg.walkU x) := by
    have ha_mem : a ∈ (Finset.univ : Finset (SrcIdx r)) := Finset.mem_univ a
    have hb_mem : b ∈ (Finset.univ.erase a : Finset (SrcIdx r)) :=
      Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ _ ha_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ ha_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    have hrest : ∏ x ∈ (Finset.univ.erase a).erase b,
        pathWeight w ((swapUTails hsep ord cfg hnot).walkU x) =
        ∏ x ∈ (Finset.univ.erase a).erase b, pathWeight w (cfg.walkU x) :=
      Finset.prod_congr rfl fun x hx ↦ by
        rw [pathWeight_swapUTails_apply]
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        change (if x = a then _ else if x = b then _ else pathWeight w (cfg.walkU x)) = _
        simp only [hxa, hxb, ↓reduceIte]
    rw [hrest, pathWeight_swapUTails_apply, pathWeight_swapUTails_apply]
    have hA : (if a = (uCollPair ord cfg hnot).1.1 then
        pathWeight w (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.1)
          (cfg.walkU (uCollPair ord cfg hnot).1.2)
          (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1)
        else if a = (uCollPair ord cfg hnot).1.2 then
          pathWeight w (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.2)
            (cfg.walkU (uCollPair ord cfg hnot).1.1)
            (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1)
        else pathWeight w (cfg.walkU a)) =
        pathWeight w (spliceWalk (cfg.walkU a) (cfg.walkU b)
          (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1) := by
      dsimp only [a, b]; simp only [↓reduceIte]
    have hB : (if b = (uCollPair ord cfg hnot).1.1 then
        pathWeight w (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.1)
          (cfg.walkU (uCollPair ord cfg hnot).1.2)
          (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1)
        else if b = (uCollPair ord cfg hnot).1.2 then
          pathWeight w (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.2)
            (cfg.walkU (uCollPair ord cfg hnot).1.1)
            (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1)
        else pathWeight w (cfg.walkU b)) =
        pathWeight w (spliceWalk (cfg.walkU b) (cfg.walkU a)
          (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1) := by
      have hba : (uCollPair ord cfg hnot).1.2 ≠ (uCollPair ord cfg hnot).1.1 := hab_ne.symm
      dsimp only [a, b]; simp only [hba, ↓reduceIte]
    rw [hA, hB, ← mul_assoc, ← mul_assoc, pathWeight_mul_spliceWalk]
  have hV : (∏ c : TgtIdx s,
      if ((swapUTails hsep ord cfg hnot).startV c).isLeft then
        pathWeight w ((swapUTails hsep ord cfg hnot).walkV c) else 1) =
      ∏ c : TgtIdx s, if (cfg.startV c).isLeft then pathWeight w (cfg.walkV c) else 1 := by
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases hL : (cfg.startV c).isLeft
    · have ⟨β, hVc⟩ : ∃ β, cfg.startV c = .inl β := by
        rcases h : cfg.startV c with β | y
        · exact ⟨β, rfl⟩
        · simp [h] at hL
      have hsL : ((swapUTails hsep ord cfg hnot).startV c).isLeft := by
        rw [swapUTails_startV, hVc]; rfl
      simp only [hsL, hL, ↓reduceIte]
      have hheq := swapUTails_walkV_heq_of_inl hsep ord cfg hnot hVc
      have hsrc : ((swapUTails hsep ord cfg hnot).startV c).elim (J c.1)
          (fun x : SrcIdx r ↦ u x.1 x.2) =
          (cfg.startV c).elim (J c.1) (fun x : SrcIdx r ↦ u x.1 x.2) := by
        rw [swapUTails_startV, hVc]; rfl
      have haux : ∀ {s₁ s₂ : V} (hs : s₁ = s₂)
          (p : _root_.TauCeti.ArrowWalk D.AdjHom s₁ (v c.1 c.2))
          (q : _root_.TauCeti.ArrowWalk D.AdjHom s₂ (v c.1 c.2)),
          HEq p q → pathWeight w p = pathWeight w q := by
        rintro s₁ _ rfl p q h; rw [eq_of_heq h]
      exact haux hsrc _ _ hheq
    · have ⟨y, hVc⟩ : ∃ y, cfg.startV c = .inr y := by
        rcases h : cfg.startV c with β | y
        · simp [h] at hL
        · exact ⟨y, rfl⟩
      have hsF : ((swapUTails hsep ord cfg hnot).startV c).isLeft = false := by
        rw [swapUTails_startV, hVc]; rfl
      have hLF : (cfg.startV c).isLeft = false := by rw [hVc]; rfl
      simp only [hsF, hLF, Bool.false_eq_true, ↓reduceIte]
  rw [hU, hV]

theorem vertices_swapVPrefixes_apply [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    (x : TgtIdx s) :
    let cd := (vCollPair ord cfg hnot).1
    let hzc := (vCollPair ord cfg hnot).2.2.1
    let hzd := (vCollPair ord cfg hnot).2.2.2.1
    ((swapVPrefixes hsep ord cfg hnot).walkV x).vertices =
      if x = cd.1 then (spliceWalk (cfg.walkV cd.2) (cfg.walkV cd.1) hzd hzc).vertices
      else if x = cd.2 then (spliceWalk (cfg.walkV cd.1) (cfg.walkV cd.2) hzc hzd).vertices
      else (cfg.walkV x).vertices := by
  have hne : (vCollPair ord cfg hnot).1.2 ≠ (vCollPair ord cfg hnot).1.1 :=
    fun h ↦ (vCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  have hcast : ∀ {s₁ s₂ : V} (hs : s₁ = s₂)
      (p : _root_.TauCeti.ArrowWalk D.AdjHom s₁ (v x.1 x.2))
      (q : _root_.TauCeti.ArrowWalk D.AdjHom s₂ (v x.1 x.2)),
      HEq p q → p.vertices = q.vertices := by
    rintro s₁ _ rfl p q h; rw [eq_of_heq h]
  rw [hcast (by rw [swapVPrefixes_startV]) _ _ (swapVPrefixes_walkV_eq hsep ord cfg hnot x)]
  dsimp only [swapVPrefixes_walkV]
  by_cases hxc : x = (vCollPair ord cfg hnot).1.1
  · simp [hxc]
  · by_cases hxd : x = (vCollPair ord cfg hnot).1.2
    · simp [hxd, hne]
    · simp [hxc, hxd]

theorem pathWeight_swapVPrefixes_apply [Finite V] {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) (x : TgtIdx s) :
    let cd := (vCollPair ord cfg hnot).1
    let hzc := (vCollPair ord cfg hnot).2.2.1
    let hzd := (vCollPair ord cfg hnot).2.2.2.1
    pathWeight w ((swapVPrefixes hsep ord cfg hnot).walkV x) =
      if x = cd.1 then pathWeight w (spliceWalk (cfg.walkV cd.2) (cfg.walkV cd.1) hzd hzc)
      else if x = cd.2 then pathWeight w (spliceWalk (cfg.walkV cd.1) (cfg.walkV cd.2) hzc hzd)
      else pathWeight w (cfg.walkV x) := by
  have hne : (vCollPair ord cfg hnot).1.2 ≠ (vCollPair ord cfg hnot).1.1 :=
    fun h ↦ (vCollPair ord cfg hnot).2.1.ne (congrArg _ h).symm
  have hcast : ∀ {s₁ s₂ : V} (hs : s₁ = s₂)
      (p : _root_.TauCeti.ArrowWalk D.AdjHom s₁ (v x.1 x.2))
      (q : _root_.TauCeti.ArrowWalk D.AdjHom s₂ (v x.1 x.2)),
      HEq p q → pathWeight w p = pathWeight w q := by
    rintro s₁ _ rfl p q h; rw [eq_of_heq h]
  rw [hcast (by rw [swapVPrefixes_startV]) _ _ (swapVPrefixes_walkV_eq hsep ord cfg hnot x)]
  dsimp only [swapVPrefixes_walkV]
  by_cases hxc : x = (vCollPair ord cfg hnot).1.1
  · simp [hxc]
  · by_cases hxd : x = (vCollPair ord cfg hnot).1.2
    · simp [hxd, hne]
    · simp [hxc, hxd]

theorem swapVPrefixes_walkU_heq_of_inl [Finite V]
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    {x : SrcIdx r} {α : Fin (p x.1)} (hUx : cfg.endU x = .inl α) :
    HEq ((swapVPrefixes hsep ord cfg hnot).walkU x) (cfg.walkU x) := by
  dsimp only [swapVPrefixes]
  have aux : ∀ (t : Fin (p x.1) ⊕ TgtIdx s) (ht : cfg.endU x = t), t = .inl α →
      ∀ (f : ∀ (val : Fin (p x.1)), cfg.endU x = .inl val →
          _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2)
            (((.inl val : Fin (p x.1) ⊕ TgtIdx s).map id (Equiv.swap (vCollPair ord cfg hnot).1.1
              (vCollPair ord cfg hnot).1.2)).elim (I x.1) fun y : TgtIdx s ↦ v y.1 y.2))
        (g : ∀ (val : TgtIdx s), cfg.endU x = .inr val →
          _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2)
            (((.inr val : Fin (p x.1) ⊕ TgtIdx s).map id (Equiv.swap (vCollPair ord cfg hnot).1.1
              (vCollPair ord cfg hnot).1.2)).elim (I x.1) fun y : TgtIdx s ↦ v y.1 y.2)),
      (∀ val ht', HEq (f val ht') (cfg.walkU x)) →
      HEq (Sum.casesOn (motive := fun t₀ ↦ cfg.endU x = t₀ →
        _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2)
          ((t₀.map id (Equiv.swap (vCollPair ord cfg hnot).1.1
            (vCollPair ord cfg hnot).1.2)).elim (I x.1) fun y : TgtIdx s ↦ v y.1 y.2))
        t f g ht) (cfg.walkU x) := by
    rintro (α₀ | y₀) ht hα f g hf
    · exact hf α₀ ht
    · exact absurd hα Sum.inr_ne_inl
  exact aux (cfg.endU x) rfl hUx _ _ fun _ _ ↦ heq_castWalk _ _ _

theorem swapVPrefixes_walkU_vertices_of_inl [Finite V]
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint)
    {x : SrcIdx r} {α : Fin (p x.1)} (hUx : cfg.endU x = .inl α) :
    ((swapVPrefixes hsep ord cfg hnot).walkU x).vertices = (cfg.walkU x).vertices := by
  have ht : ((swapVPrefixes hsep ord cfg hnot).endU x).elim (I x.1)
      (fun y : TgtIdx s ↦ v y.1 y.2) =
      (cfg.endU x).elim (I x.1) (fun y : TgtIdx s ↦ v y.1 y.2) := by
    rw [swapVPrefixes_endU, hUx]; rfl
  have haux : ∀ {t₁ t₂ : V} (ht : t₁ = t₂)
      (p : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₁)
      (q : _root_.TauCeti.ArrowWalk D.AdjHom (u x.1 x.2) t₂),
      HEq p q → p.vertices = q.vertices := by
    rintro t₁ _ rfl p q h; rw [eq_of_heq h]
  exact haux ht _ _ (swapVPrefixes_walkU_heq_of_inl hsep ord cfg hnot hUx)

theorem weight_swapVPrefixes [Finite V] {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    (swapVPrefixes hsep ord cfg hnot).weight w = cfg.weight w := by
  classical
  rw [PairedPathFamily.weight_eq_dual, PairedPathFamily.weight_eq_dual]
  let c := (vCollPair ord cfg hnot).1.1
  let d := (vCollPair ord cfg hnot).1.2
  have hcd_ne : c ≠ d := fun h ↦ (vCollPair ord cfg hnot).2.1.ne (congrArg _ h)
  have hV : (∏ x : TgtIdx s, pathWeight w ((swapVPrefixes hsep ord cfg hnot).walkV x)) =
      ∏ x : TgtIdx s, pathWeight w (cfg.walkV x) := by
    have hc_mem : c ∈ (Finset.univ : Finset (TgtIdx s)) := Finset.mem_univ c
    have hd_mem : d ∈ (Finset.univ.erase c : Finset (TgtIdx s)) :=
      Finset.mem_erase.mpr ⟨hcd_ne.symm, Finset.mem_univ d⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hc_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase c) _ hd_mem]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ hc_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase c) _ hd_mem]
    have hrest : ∏ x ∈ (Finset.univ.erase c).erase d,
        pathWeight w ((swapVPrefixes hsep ord cfg hnot).walkV x) =
        ∏ x ∈ (Finset.univ.erase c).erase d, pathWeight w (cfg.walkV x) :=
      Finset.prod_congr rfl fun x hx ↦ by
        rw [pathWeight_swapVPrefixes_apply]
        have hxd : x ≠ d := (Finset.mem_erase.mp hx).1
        have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        change (if x = c then _ else if x = d then _ else pathWeight w (cfg.walkV x)) = _
        simp only [hxc, hxd, ↓reduceIte]
    rw [hrest, pathWeight_swapVPrefixes_apply, pathWeight_swapVPrefixes_apply]
    have hC : (if c = (vCollPair ord cfg hnot).1.1 then
        pathWeight w (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
          (cfg.walkV (vCollPair ord cfg hnot).1.1)
          (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1)
        else if c = (vCollPair ord cfg hnot).1.2 then
          pathWeight w (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1)
        else pathWeight w (cfg.walkV c)) =
        pathWeight w (spliceWalk (cfg.walkV d) (cfg.walkV c)
          (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1) := by
      dsimp only [c, d]; simp only [↓reduceIte]
    have hD : (if d = (vCollPair ord cfg hnot).1.1 then
        pathWeight w (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
          (cfg.walkV (vCollPair ord cfg hnot).1.1)
          (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1)
        else if d = (vCollPair ord cfg hnot).1.2 then
          pathWeight w (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1)
        else pathWeight w (cfg.walkV d)) =
        pathWeight w (spliceWalk (cfg.walkV c) (cfg.walkV d)
          (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1) := by
      have hdc : (vCollPair ord cfg hnot).1.2 ≠ (vCollPair ord cfg hnot).1.1 := hcd_ne.symm
      dsimp only [c, d]; simp only [hdc, ↓reduceIte]
    rw [hC, hD, ← mul_assoc, ← mul_assoc, mul_comm (pathWeight w _), pathWeight_mul_spliceWalk]
  have hU : (∏ a : SrcIdx r,
      if ((swapVPrefixes hsep ord cfg hnot).endU a).isLeft then
        pathWeight w ((swapVPrefixes hsep ord cfg hnot).walkU a) else 1) =
      ∏ a : SrcIdx r, if (cfg.endU a).isLeft then pathWeight w (cfg.walkU a) else 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases hL : (cfg.endU a).isLeft
    · have ⟨α, hUa⟩ : ∃ α, cfg.endU a = .inl α := by
        rcases h : cfg.endU a with α | y
        · exact ⟨α, rfl⟩
        · simp [h] at hL
      have hsL : ((swapVPrefixes hsep ord cfg hnot).endU a).isLeft := by
        rw [swapVPrefixes_endU, hUa]; rfl
      simp only [hsL, hL, ↓reduceIte]
      have hheq := swapVPrefixes_walkU_heq_of_inl hsep ord cfg hnot hUa
      have htgt : ((swapVPrefixes hsep ord cfg hnot).endU a).elim (I a.1)
          (fun y : TgtIdx s ↦ v y.1 y.2) =
          (cfg.endU a).elim (I a.1) (fun y : TgtIdx s ↦ v y.1 y.2) := by
        rw [swapVPrefixes_endU, hUa]; rfl
      have haux : ∀ {t₁ t₂ : V} (ht : t₁ = t₂)
          (p : _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2) t₁)
          (q : _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2) t₂),
          HEq p q → pathWeight w p = pathWeight w q := by
        rintro t₁ _ rfl p q h; rw [eq_of_heq h]
      exact haux htgt _ _ hheq
    · have ⟨y, hUa⟩ : ∃ y, cfg.endU a = .inr y := by
        rcases h : cfg.endU a with α | y
        · simp [h] at hL
        · exact ⟨y, rfl⟩
      have hsF : ((swapVPrefixes hsep ord cfg hnot).endU a).isLeft = false := by
        rw [swapVPrefixes_endU, hUa]; rfl
      have hLF : (cfg.endU a).isLeft = false := by rw [hUa]; rfl
      simp only [hsF, hLF, Bool.false_eq_true, ↓reduceIte]
  rw [hU, hV]

end InvolutionOps

end BlockPathSwap

end PathPfaffians
end Papers.arxiv_2404_00281
