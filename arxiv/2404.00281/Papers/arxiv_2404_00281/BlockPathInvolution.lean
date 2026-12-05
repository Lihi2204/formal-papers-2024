/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.BlockPathSwap

/-!
# Two-Stage Block-Path Sign-Reversing Involution

Completes Stage 1 (`swapUTails`) and Stage 2 (`swapVPrefixes`) involutivity, sign-reversal, and
cross-stage preservation (`isUDisjoint_swapVPrefixes`), assembling the full sign-reversing
involution `blockPathInvolution` and cancellation identity
`sum_pairedPathFamily_eq_sum_isAllDisjoint` for Section 5 (Theorem `\label{pf2}`,
`stembridge_Mar29.tex`, lines 1057–1069) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281v1`).
All declarations live in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

section BlockPathInvolution

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
  {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}

private lemma exists_inl_of_isLeft {α β : Type*} {s : α ⊕ β} (h : s.isLeft) : ∃ a, s = .inl a := by
  cases s with
  | inl a => exact ⟨a, rfl⟩
  | inr _ => contradiction

private lemma exists_inr_of_not_isLeft {α β : Type*} {s : α ⊕ β} (h : ¬ s.isLeft) :
    ∃ b, s = .inr b := by
  cases s with
  | inl _ => exact (h rfl).elim
  | inr b => exact ⟨b, rfl⟩

private lemma heq_app {α : Sort*} {β : α → Sort*} (f : ∀ x, β x) {x y : α} (h : x = y) :
    HEq (f x) (f y) := h ▸ HEq.rfl

private lemma spliceWalk_heq_all {Q : V → V → Type*} {s₁ s₁' t₁ t₁' s₂ s₂' t₂ t₂' z z' : V}
    (hz : z = z') (hs₁ : s₁ = s₁') (ht₁ : t₁ = t₁') (hs₂ : s₂ = s₂') (ht₂ : t₂ = t₂')
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (p' : _root_.TauCeti.ArrowWalk Q s₁' t₁')
    (q : _root_.TauCeti.ArrowWalk Q s₂ t₂) (q' : _root_.TauCeti.ArrowWalk Q s₂' t₂')
    (hp : z ∈ p.vertices) (hp' : z' ∈ p'.vertices)
    (hq : z ∈ q.vertices) (hq' : z' ∈ q'.vertices)
    (heqp : HEq p p') (heqq : HEq q q') :
    HEq (spliceWalk p q hp hq) (spliceWalk p' q' hp' hq') := by
  cases hz; cases hs₁; cases ht₁; cases hs₂; cases ht₂
  cases eq_of_heq heqp; cases eq_of_heq heqq; rfl

private lemma ordSign_cast {κ : Type*} {p : κ → ℕ} {k₁ k₂ k₁' k₂' : κ}
    (hk₁ : k₁ = k₁') (hk₂ : k₂ = k₂') (h₁₂ : k₁ = k₂) (h₁₂' : k₁' = k₂')
    (α₁ : Fin (p k₁)) (α₂ : Fin (p k₂)) :
    ordSign (Fin.cast (congrArg p hk₁) α₁) (h₁₂' ▸ Fin.cast (congrArg p hk₂) α₂) =
      ordSign α₁ (h₁₂ ▸ α₂) := by
  subst hk₁; subst hk₂; rfl

private lemma ordSign_swap_cast {κ : Type*} {p : κ → ℕ} {k₁ k₂ : κ}
    (h : k₁ = k₂) (α₁ : Fin (p k₁)) (α₂ : Fin (p k₂)) :
    ordSign α₂ (h.symm ▸ α₁) = -ordSign α₁ (h ▸ α₂) := by
  subst h; exact ordSign_swap α₁ α₂

private lemma ordSign_cast_left {κ : Type*} {p : κ → ℕ} {k₁ k₂ k₁' k₂' : κ}
    (hk₁ : k₁ = k₁') (hk₂ : k₂ = k₂') (h₁₂ : k₁ = k₂) (h₁₂' : k₁' = k₂')
    (β₁ : Fin (p k₁)) (β₂ : Fin (p k₂)) :
    ordSign (h₁₂' ▸ Fin.cast (congrArg p hk₂) β₂) (Fin.cast (congrArg p hk₁) β₁) =
      ordSign (h₁₂ ▸ β₂) β₁ := by
  subst hk₁; subst hk₂; rfl

private lemma ordSign_swap_cast_right {κ : Type*} {p : κ → ℕ} {k₁ k₂ : κ}
    (h : k₁ = k₂) (α : Fin (p k₁)) (β : Fin (p k₂)) :
    ordSign (h.symm ▸ α) β = -ordSign (h ▸ β) α := by
  subst h; exact ordSign_swap β α

/-! ### 1. Stage 1 Involutivity and Sign-Reversal (`swapUTails`) -/

/-- `uCollVertex` and `uCollPair` are invariant under `swapUTails`. -/
theorem uCollVertex_swapUTails [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    let cfg' := swapUTails hsep ord cfg hnot
    ∃ (hnot' : ¬ cfg'.IsUDisjoint),
      (uCollVertex ord cfg' hnot').1 = (uCollVertex ord cfg hnot).1 ∧
      (∀ x : SrcIdx r,
        (uCollVertex ord cfg hnot).1 ∈ (cfg'.walkU x).vertices ↔
          (uCollVertex ord cfg hnot).1 ∈ (cfg.walkU x).vertices) ∧
      (uCollPair ord cfg' hnot').1 = (uCollPair ord cfg hnot).1 := by
  classical
  let _ := ord
  let cfg' := swapUTails hsep ord cfg hnot
  let z := (uCollVertex ord cfg hnot).1
  let a := (uCollPair ord cfg hnot).1.1
  let b := (uCollPair ord cfg hnot).1.2
  have hab : srcIdxEquivFin r a < srcIdxEquivFin r b := (uCollPair ord cfg hnot).2.1
  have hza : z ∈ (cfg.walkU a).vertices := (uCollPair ord cfg hnot).2.2.1
  have hzb : z ∈ (cfg.walkU b).vertices := (uCollPair ord cfg hnot).2.2.2.1
  have hminab : ∀ x : SrcIdx r, z ∈ (cfg.walkU x).vertices →
      x = a ∨ srcIdxEquivFin r b ≤ srcIdxEquivFin r x := (uCollPair ord cfg hnot).2.2.2.2
  have hab_ne : a ≠ b := fun h ↦ hab.ne (congrArg _ h)
  have hmem_z : ∀ x : SrcIdx r, z ∈ (cfg'.walkU x).vertices ↔ z ∈ (cfg.walkU x).vertices := by
    intro x; rw [vertices_swapUTails_apply]
    split_ifs with hxa hxb
    · exact iff_of_true (center_mem_spliceWalk _ _ _ _) (hxa ▸ hza)
    · exact iff_of_true (center_mem_spliceWalk _ _ _ _) (hxb ▸ hzb)
    · rfl
  have hnot' : ¬ cfg'.IsUDisjoint :=
    cfg_hasUCollision_iff.mpr ⟨z, a, b, hab_ne, (hmem_z a).mpr hza, (hmem_z b).mpr hzb⟩
  have hmin' : ∀ z' : V, (∃ x₁ x₂ : SrcIdx r, x₁ ≠ x₂ ∧ z' ∈ (cfg'.walkU x₁).vertices ∧
      z' ∈ (cfg'.walkU x₂).vertices) → z ≤ z' := by
    rintro z' ⟨x₁, x₂, hxne, hx1, hx2⟩
    by_cases hz' : z ≤ z'; · exact hz'
    have hlt : z' < z := lt_of_not_ge hz'
    have hprefix_sub {y : SrcIdx r} (hy : z' ∈ (cfg'.walkU y).vertices) :
        z' ∈ (cfg.walkU y).vertices := by
      rw [vertices_swapUTails_apply] at hy
      change z' ∈ (if y = (uCollPair ord cfg hnot).1.1 then
          (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.1)
            (cfg.walkU (uCollPair ord cfg hnot).1.2)
            (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1).vertices
        else if y = (uCollPair ord cfg hnot).1.2 then
          (spliceWalk (cfg.walkU (uCollPair ord cfg hnot).1.2)
            (cfg.walkU (uCollPair ord cfg hnot).1.1)
            (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1).vertices
        else (cfg.walkU y).vertices) at hy
      split_ifs at hy with h1 h2
      · subst h1; rw [mem_vertices_spliceWalk] at hy
        rcases hy with hp | hs
        · exact splitPrefix_comp_splitSuffix _ hza ▸
            (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
        · exact (not_le_of_gt hlt (ord_le_of_mem_splitSuffix ord hord hzb hs)).elim
      · subst h2; rw [mem_vertices_spliceWalk] at hy
        rcases hy with hp | hs
        · exact splitPrefix_comp_splitSuffix _ hzb ▸
            (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
        · exact (not_le_of_gt hlt (ord_le_of_mem_splitSuffix ord hord hza hs)).elim
      · exact hy
    exact (not_le_of_gt hlt ((uCollVertex ord cfg hnot).2.2 z'
      ⟨x₁, x₂, hxne, hprefix_sub hx1, hprefix_sub hx2⟩)).elim
  have hz_eq : (uCollVertex ord cfg' hnot').1 = z :=
    le_antisymm ((uCollVertex ord cfg' hnot').2.2 z ⟨a, b, hab_ne, (hmem_z a).mpr hza,
      (hmem_z b).mpr hzb⟩) (hmin' _ (uCollVertex ord cfg' hnot').2.1)
  refine ⟨hnot', hz_eq, hmem_z, ?_⟩
  exact uCollPair_unique ord cfg' hnot' hab
    (hz_eq ▸ (hmem_z a).mpr hza) (hz_eq ▸ (hmem_z b).mpr hzb)
    fun x hx ↦ hminab x ((hmem_z x).mp (hz_eq ▸ hx))

private lemma swapUTails_swapUTails [Finite V] (hD : D.IsAcyclic)
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    ∃ (hnot' : ¬ (swapUTails hsep ord cfg hnot).IsUDisjoint),
      swapUTails hsep ord (swapUTails hsep ord cfg hnot) hnot' = cfg := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let cfg' := swapUTails hsep ord cfg hnot
  obtain ⟨hnot', hz_eq, _, hp_eq⟩ := uCollVertex_swapUTails hsep ord hord cfg hnot
  refine ⟨hnot', ?_⟩
  let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
  let a' := (uCollPair ord cfg' hnot').1.1; let b' := (uCollPair ord cfg' hnot').1.2
  have ha' : a' = a := congrArg Prod.fst hp_eq
  have hb' : b' = b := congrArg Prod.snd hp_eq
  have hπ : (swapUTails hsep ord cfg' hnot').π = cfg.π := by
    rw [swapUTails_π, swapUTails_π]
    rw [show (uCollPair ord cfg' hnot').1.1 = (uCollPair ord cfg hnot).1.1 from ha',
      show (uCollPair ord cfg' hnot').1.2 = (uCollPair ord cfg hnot).1.2 from hb',
      Matrix.OneFactor.swapVertices_involutive]
  have heU : (swapUTails hsep ord cfg' hnot').endU = cfg.endU := by
    ext x
    rw [swapUTails_endU]
    have hsw : Equiv.swap a b (Equiv.swap a' b' x) = x := by
      rw [ha', hb', Equiv.swap_apply_self]
    have hcongr : ∀ (y : SrcIdx r) (hy : y = x)
        (h₁ : y.1 = (Equiv.swap a' b' x).1 ∨ ¬ (cfg.endU y).isLeft)
        (t' : Fin (p (Equiv.swap a' b' x).1) ⊕ TgtIdx s)
        (ht' : t' = swapIdxSum (cfg.endU y) h₁)
        (h₂ : (Equiv.swap a' b' x).1 = x.1 ∨ ¬ t'.isLeft),
        swapIdxSum t' h₂ = cfg.endU x := by
      rintro y rfl h₁ t' rfl h₂; exact swapIdxSum_swapIdxSum _ h₁ h₂
    exact hcongr (Equiv.swap a b (Equiv.swap a' b' x)) hsw _ _
      (swapUTails_endU hsep ord cfg hnot (Equiv.swap a' b' x)) _
  have hsV : (swapUTails hsep ord cfg' hnot').startV = cfg.startV := by
    ext c; rw [swapUTails_startV, swapUTails_startV]
    rcases cfg.startV c with β | y
    · rfl
    · simp only [Sum.map_inr]; congr 1
      dsimp only [a, b, a', b'] at ha' hb'
      rw [ha', hb', Equiv.swap_apply_self]
  refine PairedPathFamily.ext_of_unmatchedV hπ heU hsV (fun x ↦ ?_) fun c hc ↦ ?_
  · have htarg (y : SrcIdx r) :
        (cfg'.endU y).elim (I y.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) =
          (cfg.endU (Equiv.swap a b y)).elim (I (Equiv.swap a b y).1)
            fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2 := by
      rw [show cfg'.endU y = _ from swapUTails_endU hsep ord cfg hnot y]
      exact elim_swapIdxSum I (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) _ _
    have hAB : (cfg'.endU a').elim (I a'.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) =
        (cfg.endU b).elim (I b.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) := by
      rw [htarg a', ha', Equiv.swap_apply_left]
    have hBA : (cfg'.endU b').elim (I b'.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) =
        (cfg.endU a).elim (I a.1) (fun c₀ : TgtIdx s ↦ v c₀.1 c₀.2) := by
      rw [htarg b', hb', Equiv.swap_apply_right]
    have huA : u a'.1 a'.2 = u a.1 a.2 := congrArg (fun y : SrcIdx r ↦ u y.1 y.2) ha'
    have huB : u b'.1 b'.2 = u b.1 b.2 := congrArg (fun y : SrcIdx r ↦ u y.1 y.2) hb'
    have hwA : HEq (cfg'.walkU a') (spliceWalk (cfg.walkU a) (cfg.walkU b)
        (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1) :=
      (heq_app cfg'.walkU ha').trans (swapUTails_walkU_heq_left hsep ord cfg hnot)
    have hwB : HEq (cfg'.walkU b') (spliceWalk (cfg.walkU b) (cfg.walkU a)
        (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1) :=
      (heq_app cfg'.walkU hb').trans (swapUTails_walkU_heq_right hsep ord cfg hnot)
    by_cases hxa : x = a
    · have hxa' : x = a' := hxa.trans ha'.symm
      have hw_out := (heq_app (swapUTails hsep ord cfg' hnot').walkU hxa').trans
        (swapUTails_walkU_heq_left hsep ord cfg' hnot')
      have hsp := spliceWalk_heq_all hz_eq huA hAB huB hBA (cfg'.walkU a')
        (spliceWalk (cfg.walkU a) (cfg.walkU b)
          (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1)
        (cfg'.walkU b')
        (spliceWalk (cfg.walkU b) (cfg.walkU a)
          (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1)
        (uCollPair ord cfg' hnot').2.2.1 (center_mem_spliceWalk _ _ _ _)
        (uCollPair ord cfg' hnot').2.2.2.1 (center_mem_spliceWalk _ _ _ _) hwA hwB
      have hinv := heq_of_eq (spliceWalk_involutive hQ (cfg.walkU a) (cfg.walkU b)
        (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1
        (center_mem_spliceWalk _ _ _ _) (center_mem_spliceWalk _ _ _ _))
      exact (hw_out.trans hsp).trans (hinv.trans (heq_app cfg.walkU hxa.symm))
    · by_cases hxb : x = b
      · have hxb' : x = b' := hxb.trans hb'.symm
        have hw_out := (heq_app (swapUTails hsep ord cfg' hnot').walkU hxb').trans
          (swapUTails_walkU_heq_right hsep ord cfg' hnot')
        have hsp := spliceWalk_heq_all hz_eq huB hBA huA hAB (cfg'.walkU b')
          (spliceWalk (cfg.walkU b) (cfg.walkU a)
            (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1)
          (cfg'.walkU a')
          (spliceWalk (cfg.walkU a) (cfg.walkU b)
            (uCollPair ord cfg hnot).2.2.1 (uCollPair ord cfg hnot).2.2.2.1)
          (uCollPair ord cfg' hnot').2.2.2.1 (center_mem_spliceWalk _ _ _ _)
          (uCollPair ord cfg' hnot').2.2.1 (center_mem_spliceWalk _ _ _ _) hwB hwA
        have hinv := heq_of_eq (spliceWalk_involutive hQ (cfg.walkU b) (cfg.walkU a)
          (uCollPair ord cfg hnot).2.2.2.1 (uCollPair ord cfg hnot).2.2.1
          (center_mem_spliceWalk _ _ _ _) (center_mem_spliceWalk _ _ _ _))
        exact (hw_out.trans hsp).trans (hinv.trans (heq_app cfg.walkU hxb.symm))
      · have hxna' : x ≠ a' := fun h ↦ hxa (h.trans ha')
        have hxnb' : x ≠ b' := fun h ↦ hxb (h.trans hb')
        exact (swapUTails_walkU_heq_of_ne hsep ord cfg' hnot' hxna' hxnb').trans
          (swapUTails_walkU_heq_of_ne hsep ord cfg hnot hxa hxb)
  · have hc0 : (cfg.startV c).isLeft := hsV ▸ hc
    obtain ⟨β, hVc⟩ := exists_inl_of_isLeft hc0
    have hVc' : cfg'.startV c = .inl β := by rw [swapUTails_startV, hVc]; rfl
    exact (swapUTails_walkV_heq_of_inl hsep ord cfg' hnot' hVc').trans
      (swapUTails_walkV_heq_of_inl hsep ord cfg hnot hVc)

private lemma sign_swapUTails [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsUDisjoint) :
    (swapUTails hsep ord cfg hnot).sign = -cfg.sign := by
  classical
  let e := pfaffianIdxEquiv r s heven
  let cfg' := swapUTails hsep ord cfg hnot
  let a := (uCollPair ord cfg hnot).1.1; let b := (uCollPair ord cfg hnot).1.2
  have hab : srcIdxEquivFin r a < srcIdxEquivFin r b := (uCollPair ord cfg hnot).2.1
  have hab_lt : e (.inl a) < e (.inl b) :=
    (pfaffianIdxEquiv_inl_lt_inl_iff (r := r) (s := s) (heven := heven)).mpr
      ((srcIdxEquivFin_lt_iff r).mp hab)
  have hza := (uCollPair ord cfg hnot).2.2.1
  have hzb := (uCollPair ord cfg hnot).2.2.2.1
  have hπ' : cfg'.π = cfg.π.swapVertices (e (.inl a)) (e (.inl b)) := swapUTails_π _ _ _ _
  have hendU_inl_of {x y : SrcIdx r} (hsw : Equiv.swap a b x = y) (hk : y.1 = x.1)
      {γ : Fin (p y.1)} (hU : cfg.endU y = .inl γ) :
      cfg'.endU x = .inl (Fin.cast (congrArg p hk) γ) := by
    subst y
    rw [show cfg'.endU x = _ from swapUTails_endU hsep ord cfg hnot x]
    have haux : ∀ (t : Fin (p (Equiv.swap a b x).1) ⊕ TgtIdx s)
        (ht : (Equiv.swap a b x).1 = x.1 ∨ ¬ t.isLeft),
        t = .inl γ → swapIdxSum t ht = .inl (Fin.cast (congrArg p hk) γ) := by
      rintro (γ₀ | d) ht heq
      · cases Sum.inl.inj heq; simp only [swapIdxSum_inl]
      · exact absurd heq Sum.inr_ne_inl
    exact haux (cfg.endU (Equiv.swap a b x)) _ hU
  have hendU_inr_of {x y : SrcIdx r} (hsw : Equiv.swap a b x = y) {d : TgtIdx s}
      (hU : cfg.endU y = .inr d) : cfg'.endU x = .inr d := by
    subst y
    rw [show cfg'.endU x = _ from swapUTails_endU hsep ord cfg hnot x]
    have haux : ∀ (t : Fin (p (Equiv.swap a b x).1) ⊕ TgtIdx s)
        (ht : (Equiv.swap a b x).1 = x.1 ∨ ¬ t.isLeft), t = .inr d → swapIdxSum t ht = .inr d := by
      rintro (γ₀ | d₀) ht heq
      · exact absurd heq Sum.inl_ne_inr
      · cases Sum.inr.inj heq; rfl
    exact haux (cfg.endU (Equiv.swap a b x)) _ hU
  by_cases hpair : cfg.π (e (.inl a)) = e (.inl b)
  · have hblk_ab : a.1 = b.1 := (isAdmissibleOneFactor_iff.mp cfg.adm).1 a b hpair
    have hπ_eq : cfg'.π = cfg.π := by rw [hπ', swapVertices_eq_self_of_apply_eq cfg.π hpair]
    have hLa : (cfg.endU a).isLeft := cfg.endU_isLeft_of_inl_pair hpair
    have hLb : (cfg.endU b).isLeft := cfg.endU_isLeft_of_inl_pair (cfg.π.apply_eq_iff.mp hpair)
    obtain ⟨α, hUa⟩ := exists_inl_of_isLeft hLa
    obtain ⟨β, hUb⟩ := exists_inl_of_isLeft hLb
    have hUa' : cfg'.endU a = .inl (Fin.cast (congrArg p hblk_ab.symm) β) :=
      hendU_inl_of (Equiv.swap_apply_left a b) hblk_ab.symm hUb
    have hUb' : cfg'.endU b = .inl (Fin.cast (congrArg p hblk_ab) α) :=
      hendU_inl_of (Equiv.swap_apply_right a b) hblk_ab hUa
    have hpt : ∀ arc ∈ cfg.π.arcSet, arc ≠ (e (.inl a), e (.inl b)) →
        cfg'.arcSign arc = cfg.arcSign arc := by
      intro ⟨p₁, p₂⟩ hp hne
      obtain ⟨x₁, rfl⟩ := e.surjective p₁; obtain ⟨x₂, rfl⟩ := e.surjective p₂
      rcases x₁ with x₁ | c₁ <;> rcases x₂ with x₂ | c₂
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inl]
        have hx1_ne_a : x₁ ≠ a := fun h ↦ by
          subst h; apply hne; ext
          · rfl
          · rw [← (Matrix.OneFactor.mem_arcSet.mp hp).2, hpair]
        have hx1_ne_b : x₁ ≠ b := fun h ↦ by
          subst h; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp hp
          dsimp only at hlt hπ
          rw [← hπ, cfg.π.apply_eq_iff.mp hpair] at hlt; exact lt_asymm hab_lt hlt
        have hx2_ne_a : x₂ ≠ a := fun h ↦ by
          subst h; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp hp
          have := cfg.π.apply_eq_iff.mp hπ; rw [hpair] at this; exact lt_asymm hab_lt (this ▸ hlt)
        have hx2_ne_b : x₂ ≠ b := fun h ↦ by
          subst h; apply hne; ext
          · have := (Matrix.OneFactor.mem_arcSet.mp hp).2
            rw [← cfg.π.apply_eq_iff.mp this, cfg.π.apply_eq_iff.mp hpair]
          · rfl
        have hendU_fix (x : SrcIdx r) (hxa : x ≠ a) (hxb : x ≠ b) :
            cfg'.endU x = cfg.endU x := by
          have hsw : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
          rcases hUx : cfg.endU x with γ | d
          · exact hendU_inl_of hsw rfl hUx
          · exact hendU_inr_of hsw hUx
        rw [hendU_fix x₁ hx1_ne_a hx1_ne_b, hendU_fix x₂ hx2_ne_a hx2_ne_b]
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inr]
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inr_inl]
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inr_inr]
        split_ifs with hk; swap; · rfl
        rw [swapUTails_startV, swapUTails_startV]
        rcases cfg.startV c₁ with β₁ | a₁ <;> rcases cfg.startV c₂ with β₂ | a₂ <;> rfl
    have hmem : (e (.inl a), e (.inl b)) ∈ cfg.π.arcSet :=
      Matrix.OneFactor.mem_arcSet.mpr ⟨hab_lt, hpair⟩
    have hprod : (∏ arc ∈ cfg'.π.arcSet, cfg'.arcSign arc) =
        -∏ arc ∈ cfg.π.arcSet, cfg.arcSign arc := by
      rw [hπ_eq, ← Finset.mul_prod_erase cfg.π.arcSet cfg'.arcSign hmem,
        ← Finset.mul_prod_erase cfg.π.arcSet cfg.arcSign hmem,
        Finset.prod_congr rfl fun arc harc ↦ hpt arc (Finset.mem_erase.mp harc).2
          (Finset.mem_erase.mp harc).1]
      dsimp only [e]
      simp only [PairedPathFamily.arcSign_inl_inl, hblk_ab, ↓reduceDIte, hUa', hUb', hUa, hUb]
      rw [ordSign_cast hblk_ab.symm hblk_ab hblk_ab.symm hblk_ab β α,
        ordSign_swap_cast hblk_ab α β]
      ring
    change cfg'.sign = -cfg.sign
    rw [PairedPathFamily.sign_def, PairedPathFamily.sign_def, hprod, hπ_eq]; ring
  · have hsign_π : (Matrix.oneFactorSign cfg'.π : ℤ) =
        (-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inl a)) (e (.inl b))) *
          (Matrix.oneFactorSign cfg.π : ℤ) := by
      rw [hπ', oneFactorSign_swapVertices_exact cfg.π hab_lt hpair]
      simp [Units.val_mul, Units.val_pow_eq_pow_val]
    let sw := Equiv.swap (e (.inl a)) (e (.inl b))
    have hsw_inl (x : SrcIdx r) : sw (e (.inl x)) = e (.inl (Equiv.swap a b x)) := by
      by_cases h1 : x = a; · subst h1; simp [sw]
      by_cases h2 : x = b; · subst h2; simp [sw]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (Sum.inl.inj (e.injective h))) (fun h ↦ h2 (Sum.inl.inj (e.injective h)))]
    have hsw_inr (c : TgtIdx s) : sw (e (.inr c)) = e (.inr c) :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inr_ne_inl (e.injective h))
        (fun h ↦ Sum.inr_ne_inl (e.injective h))
    have hprod : (∏ q ∈ cfg'.π.arcSet, cfg'.arcSign q) =
        (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inl a)) (e (.inl b)) *
          ∏ p ∈ cfg.π.arcSet, cfg.arcSign p := by
      rw [hπ']
      refine prod_arcSet_swapVertices_sign cfg.π hab_lt hpair cfg.arcSign cfg'.arcSign ?_
      intro ⟨p₁, p₂⟩ hp
      obtain ⟨hlt, hπp⟩ := Matrix.OneFactor.mem_arcSet.mp hp
      obtain ⟨x₁, rfl⟩ := e.surjective p₁; obtain ⟨x₂, rfl⟩ := e.surjective p₂
      dsimp only
      rcases x₁ with x₁ | c₁ <;> rcases x₂ with x₂ | c₂
      · rw [hsw_inl, hsw_inl]
        have hblk : x₁.1 = x₂.1 := (isAdmissibleOneFactor_iff.mp cfg.adm).1 x₁ x₂ hπp
        have hL1 : (cfg.endU x₁).isLeft := cfg.endU_isLeft_of_inl_pair hπp
        have hL2 : (cfg.endU x₂).isLeft := cfg.endU_isLeft_of_inl_pair (cfg.π.apply_eq_iff.mp hπp)
        obtain ⟨α₁, hU1⟩ := exists_inl_of_isLeft hL1
        obtain ⟨α₂, hU2⟩ := exists_inl_of_isLeft hL2
        let x₁' := Equiv.swap a b x₁; let x₂' := Equiv.swap a b x₂
        have hsame (x : SrcIdx r) (hzx : (cfg.endU x).isLeft) : x.1 = (Equiv.swap a b x).1 := by
          by_cases h1 : x = a
          · subst h1; rw [Equiv.swap_apply_left]
            exact uColl_same_block_of_endU_isLeft hsep hza hzb hzx
          · by_cases h2 : x = b
            · subst h2; rw [Equiv.swap_apply_right]
              exact uColl_same_block_of_endU_isLeft hsep hzb hza hzx
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hk1 : x₁.1 = x₁'.1 := hsame x₁ hL1
        have hk2 : x₂.1 = x₂'.1 := hsame x₂ hL2
        have hblk' : x₁'.1 = x₂'.1 := hk1.symm.trans (hblk.trans hk2)
        have hU1' : cfg'.endU x₁' = .inl (Fin.cast (congrArg p hk1) α₁) :=
          hendU_inl_of (Equiv.swap_apply_self a b x₁) hk1 hU1
        have hU2' : cfg'.endU x₂' = .inl (Fin.cast (congrArg p hk2) α₂) :=
          hendU_inl_of (Equiv.swap_apply_self a b x₂) hk2 hU2
        have hne_sw : e (.inl x₁') ≠ e (.inl x₂') :=
          fun h ↦ hlt.ne (sw.injective (hsw_inl x₁ ▸ hsw_inl x₂ ▸ h))
        by_cases hlt' : e (.inl x₁') < e (.inl x₂')
        · have hnot' : ¬ e (.inl x₂') < e (.inl x₁') := not_lt_of_gt hlt'
          rw [ite_eq_left hlt', ite_eq_right hnot', one_mul]
          change cfg'.arcSign (e (.inl x₁'), e (.inl x₂')) = cfg.arcSign (e (.inl x₁), e (.inl x₂))
          dsimp only [e]
          simp only [PairedPathFamily.arcSign_inl_inl, hblk, hblk', ↓reduceDIte, hU1, hU2,
            hU1', hU2']
          exact ordSign_cast hk1 hk2 hblk hblk' α₁ α₂
        · have hflip' : e (.inl x₂') < e (.inl x₁') :=
            lt_of_le_of_ne (not_lt.mp hlt') hne_sw.symm
          rw [ite_eq_right hlt', ite_eq_left hflip']
          change cfg'.arcSign (e (.inl x₂'), e (.inl x₁')) =
            (-1 : ℤ) * cfg.arcSign (e (.inl x₁), e (.inl x₂))
          dsimp only [e]
          simp only [PairedPathFamily.arcSign_inl_inl, hblk, hblk'.symm, ↓reduceDIte, hU1,
            hU2, hU1', hU2']
          rw [ordSign_cast hk2 hk1 hblk.symm hblk'.symm α₂ α₁, ordSign_swap_cast hblk α₁ α₂]
          ring
      · rw [hsw_inl, hsw_inr]
        have hlt1 : e (.inl (Equiv.swap a b x₁)) < e (.inr c₂) :=
          pfaffianIdxEquiv_inl_lt_inr _ _ _ _ _
        have hnot_lt : ¬ e (.inr c₂) < e (.inl (Equiv.swap a b x₁)) :=
          not_pfaffianIdxEquiv_inr_lt_inl _ _ _ _ _
        simp only [hlt1, ↓reduceIte, hnot_lt, one_mul]
        dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inr]
      · exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven c₁ x₂ hlt).elim
      · rw [hsw_inr, hsw_inr]
        simp only [hlt, ↓reduceIte, not_lt_of_gt hlt, one_mul]
        dsimp only [e]; simp only [PairedPathFamily.arcSign_inr_inr]
        split_ifs with hk; swap; · rfl
        rw [swapUTails_startV, swapUTails_startV]
        rcases cfg.startV c₁ with β₁ | a₁ <;> rcases cfg.startV c₂ with β₂ | a₂ <;> rfl
    change cfg'.sign = -cfg.sign
    rw [PairedPathFamily.sign_def, PairedPathFamily.sign_def, hsign_π, hprod]
    have hpow : (-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inl a)) (e (.inl b))) *
        (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inl a)) (e (.inl b)) = -1 := by
      rw [← pow_add, show 1 + betweenPairCount cfg.π (e (.inl a)) (e (.inl b)) +
        betweenPairCount cfg.π (e (.inl a)) (e (.inl b)) =
        1 + 2 * betweenPairCount cfg.π (e (.inl a)) (e (.inl b)) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one]
    calc _ = ((-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inl a)) (e (.inl b))) *
          (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inl a)) (e (.inl b))) *
          ((Matrix.oneFactorSign cfg.π : ℤ) * ∏ p ∈ cfg.π.arcSet, cfg.arcSign p) := by ring
      _ = -((Matrix.oneFactorSign cfg.π : ℤ) *
            ∏ p ∈ cfg.π.arcSet, cfg.arcSign p) := by rw [hpow]; ring

/-! ### 2. Stage 2 Involutivity, Cross-Stage Preservation, and Sign-Reversal (`swapVPrefixes`) -/

private lemma isUDisjoint_swapVPrefixes [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hU : cfg.IsUDisjoint) (hnot : ¬ cfg.IsVDisjoint) :
    (swapVPrefixes hsep ord cfg hnot).IsUDisjoint := by
  let _ := ord
  have hU' : Pairwise fun a₁ a₂ ↦ AreVertexDisjoint (cfg.walkU a₁) (cfg.walkU a₂) :=
    PairedPathFamily.isUDisjoint_iff.mp hU
  let cfg' := swapVPrefixes hsep ord cfg hnot
  let z := (vCollVertex ord cfg hnot).1
  let c := (vCollPair ord cfg hnot).1.1
  let d := (vCollPair ord cfg hnot).1.2
  have hcd : tgtIdxRevEquivFin s c < tgtIdxRevEquivFin s d := (vCollPair ord cfg hnot).2.1
  have hzc : z ∈ (cfg.walkV c).vertices := (vCollPair ord cfg hnot).2.2.1
  have hzd : z ∈ (cfg.walkV d).vertices := (vCollPair ord cfg hnot).2.2.2.1
  have hcd_ne : c ≠ d := fun h ↦ hcd.ne (congrArg _ h)
  have hu_at_most_one : ∀ (x₁ x₂ : SrcIdx r) (y₁ y₂ : TgtIdx s),
      x₁ ≠ x₂ → cfg.endU x₁ = .inr y₁ → cfg.endU x₂ = .inr y₂ →
      z ∈ (cfg.walkV y₁).vertices → z ∈ (cfg.walkV y₂).vertices → False := by
    intro x₁ x₂ y₁ y₂ hne hx1 hx2 hy1 hy2
    have h1 := (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.endU_inr_iff x₁ y₁).mp hx1)).1
    have h2 := (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.endU_inr_iff x₂ y₂).mp hx2)).1
    exact areVertexDisjoint_iff.mp (hU' hne) z (h1 ▸ hy1) (h2 ▸ hy2)
  have hu_inj_inr : ∀ {x₁ x₂ : SrcIdx r} {y : TgtIdx s},
      cfg.endU x₁ = .inr y → cfg.endU x₂ = .inr y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    have hm1 := (cfg.startV_inr_iff y x₁).mpr ((cfg.endU_inr_iff x₁ y).mp h1)
    have hm2 := (cfg.startV_inr_iff y x₂).mpr ((cfg.endU_inr_iff x₂ y).mp h2)
    exact Sum.inr.inj (hm1.symm.trans hm2)
  have huv_pair (x : SrcIdx r) (y : TgtIdx s) (h : cfg.endU x = .inr y) :
      (cfg'.walkU x).vertices = (cfg'.walkV (Equiv.swap c d y)).vertices := by
    have huv' : uvPaired r s heven cfg'.π x (Equiv.swap c d y) := by
      rw [← cfg'.endU_inr_iff, show cfg'.endU x = _ from swapVPrefixes_endU hsep ord cfg hnot x,
        h]
      rfl
    exact (cfg'.vertices_walkU_eq_walkV.{_, 0} huv').1
  have hV_disj_of_endU_inl {x : SrcIdx r} {α : Fin (p x.1)} (hUx : cfg.endU x = .inl α)
      (y : TgtIdx s) : AreVertexDisjoint (cfg.walkV y) (cfg'.walkU x) := by
    rw [areVertexDisjoint_iff, swapVPrefixes_walkU_vertices_of_inl hsep ord cfg hnot hUx]
    intro w hw hw'
    by_cases hVL : (cfg.startV y).isLeft
    · obtain ⟨β, hVy⟩ := exists_inl_of_isLeft hVL
      exact areVertexDisjoint_iff.mp
        ((isBlockDSeparated_iff.mp hsep).2.2 x.1 x.2 α y.1 β y.2
          (castWalk rfl (by simp [hUx]) (cfg.walkU x))
          (castWalk (by simp [hVy]) rfl (cfg.walkV y))) w (by simpa using hw') (by simpa using hw)
    · obtain ⟨a, hVy⟩ := exists_inr_of_not_isLeft hVL
      have hax : a ≠ x := fun h ↦ by
        have := (cfg.endU_inr_iff a y).mpr ((cfg.startV_inr_iff y a).mp hVy)
        rw [h, hUx] at this; exact Sum.inr_ne_inl this.symm
      have hws' : w ∈ (cfg.walkU a).vertices :=
        (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.startV_inr_iff y a).mp hVy)).1 ▸ hw
      exact areVertexDisjoint_iff.mp (hU' hax) w hws' hw'
  have hwalkU_disj_other : ∀ (x : SrcIdx r) (y : TgtIdx s),
      cfg.endU x = .inr y → ∀ x' : SrcIdx r, x' ≠ x →
        AreVertexDisjoint (cfg.walkV y) (cfg'.walkU x') := by
    intro x y hxy x' hne
    have hm_xy := (cfg.endU_inr_iff x y).mp hxy
    have hx_vert := (cfg.vertices_walkU_eq_walkV.{_, 0} hm_xy).1
    rw [areVertexDisjoint_iff]; intro w hw hw'
    rcases hUx' : cfg.endU x' with α' | y'
    · exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hUx' y) w hw hw'
    · have hy'_ne : y' ≠ y := fun h ↦ hne (hu_inj_inr (h ▸ hUx') hxy)
      rw [huv_pair x' y' hUx', vertices_swapVPrefixes_apply] at hw'
      change w ∈ (if Equiv.swap c d y' = (vCollPair ord cfg hnot).1.1 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1).vertices
        else if Equiv.swap c d y' = (vCollPair ord cfg hnot).1.2 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1).vertices
        else (cfg.walkV (Equiv.swap c d y')).vertices) at hw'
      split_ifs at hw' with hsw_c hsw_d
      · have hsw_c' : Equiv.swap c d y' = c := hsw_c
        have hy'_d : y' = d := by
          have h := congrArg (Equiv.swap c d) hsw_c'
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h; exact h
        by_cases hyc : y = c
        · exact hu_at_most_one x x' c d hne.symm (hyc ▸ hxy) (hy'_d ▸ hUx') hzc hzd
        · by_cases hyd : y = d
          · exact hy'_ne (hy'_d.trans hyd.symm)
          · rw [mem_vertices_spliceWalk] at hw'
            rcases hw' with hp | hs
            · have hwd : w ∈ (cfg.walkV d).vertices :=
                splitPrefix_comp_splitSuffix (cfg.walkV d) hzd ▸
                  (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
              have hw_x' : w ∈ (cfg.walkU x').vertices :=
                (cfg.vertices_walkU_eq_walkV.{_, 0}
                  ((cfg.endU_inr_iff x' d).mp (hy'_d ▸ hUx'))).1 ▸ hwd
              exact areVertexDisjoint_iff.mp (hU' hne.symm) w (hx_vert.symm ▸ hw) hw_x'
            · have hwc : w ∈ (cfg.walkV c).vertices :=
                splitPrefix_comp_splitSuffix (cfg.walkV c) hzc ▸
                  (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
              have hle : z ≤ w := ord_le_of_mem_splitSuffix ord hord hzc hs
              have hmax : w ≤ z := (vCollVertex ord cfg hnot).2.2 w ⟨y, c, hyc, hw, hwc⟩
              exact hu_at_most_one x x' y d hne.symm hxy (hy'_d ▸ hUx')
                ((le_antisymm hmax hle) ▸ hw) hzd
      · have hsw_d' : Equiv.swap c d y' = d := hsw_d
        have hy'_c : y' = c := by
          have h := congrArg (Equiv.swap c d) hsw_d'
          rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h; exact h
        by_cases hyd : y = d
        · exact hu_at_most_one x x' d c hne.symm (hyd ▸ hxy) (hy'_c ▸ hUx') hzd hzc
        · by_cases hyc : y = c
          · exact hy'_ne (hy'_c.trans hyc.symm)
          · rw [mem_vertices_spliceWalk] at hw'
            rcases hw' with hp | hs
            · have hwc : w ∈ (cfg.walkV c).vertices :=
                splitPrefix_comp_splitSuffix (cfg.walkV c) hzc ▸
                  (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
              have hw_x' : w ∈ (cfg.walkU x').vertices :=
                (cfg.vertices_walkU_eq_walkV.{_, 0}
                  ((cfg.endU_inr_iff x' c).mp (hy'_c ▸ hUx'))).1 ▸ hwc
              exact areVertexDisjoint_iff.mp (hU' hne.symm) w (hx_vert.symm ▸ hw) hw_x'
            · have hwd : w ∈ (cfg.walkV d).vertices :=
                splitPrefix_comp_splitSuffix (cfg.walkV d) hzd ▸
                  (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
              have hle : z ≤ w := ord_le_of_mem_splitSuffix ord hord hzd hs
              have hmax : w ≤ z := (vCollVertex ord cfg hnot).2.2 w ⟨y, d, hyd, hw, hwd⟩
              exact hu_at_most_one x x' y c hne.symm hxy (hy'_c ▸ hUx')
                ((le_antisymm hmax hle) ▸ hw) hzc
      · have hy'_ne_c : y' ≠ c := fun h ↦
          hsw_d (by change Equiv.swap c d y' = d; rw [h, Equiv.swap_apply_left])
        have hy'_ne_d : y' ≠ d := fun h ↦
          hsw_c (by change Equiv.swap c d y' = c; rw [h, Equiv.swap_apply_right])
        rw [Equiv.swap_apply_of_ne_of_ne hy'_ne_c hy'_ne_d] at hw'
        have hw_x' : w ∈ (cfg.walkU x').vertices :=
          (cfg.vertices_walkU_eq_walkV.{_, 0} ((cfg.endU_inr_iff x' y').mp hUx')).1 ▸ hw'
        exact areVertexDisjoint_iff.mp (hU' hne.symm) w (hx_vert.symm ▸ hw) hw_x'
  have hspliced_disj {x₁ x₂ : SrcIdx r} {y₁ y₂_sw : TgtIdx s} (hne : x₁ ≠ x₂)
      (hU1 : cfg.endU x₁ = .inr y₁) (hy1_mem : z ∈ (cfg.walkV y₁).vertices)
      (hy2_mem : z ∈ (cfg.walkV y₂_sw).vertices) (hsw : Equiv.swap c d y₁ = y₂_sw)
      (hcd_eq : (y₁ = c ∧ y₂_sw = d) ∨ (y₁ = d ∧ y₂_sw = c))
      (hpair_v : (cfg'.walkV y₂_sw).vertices =
        (spliceWalk (cfg.walkV y₁) (cfg.walkV y₂_sw) hy1_mem hy2_mem).vertices) :
      AreVertexDisjoint (cfg'.walkU x₁) (cfg'.walkU x₂) := by
    rw [areVertexDisjoint_iff]; intro w hw hw'
    rw [huv_pair x₁ y₁ hU1, hsw, hpair_v, mem_vertices_spliceWalk] at hw
    rcases hw with hp | hs
    · have hw1 : w ∈ (cfg.walkV y₁).vertices :=
        splitPrefix_comp_splitSuffix (cfg.walkV y₁) hy1_mem ▸
          (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
      exact areVertexDisjoint_iff.mp (hwalkU_disj_other x₁ y₁ hU1 x₂ hne.symm) w hw1 hw'
    · have hw2 : w ∈ (cfg.walkV y₂_sw).vertices :=
        splitPrefix_comp_splitSuffix (cfg.walkV y₂_sw) hy2_mem ▸
          (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
      have hle : z ≤ w := ord_le_of_mem_splitSuffix ord hord hy2_mem hs
      rcases hU2 : cfg.endU x₂ with α₂ | y₂
      · exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU2 y₂_sw) w hw2 hw'
      · have hy2_ne_1 : y₂ ≠ y₁ := fun h ↦ hne (hu_inj_inr hU1 (h ▸ hU2))
        by_cases hy2_sw : y₂ = y₂_sw
        · subst hy2_sw; exact hu_at_most_one x₁ x₂ y₁ y₂ hne hU1 hU2 hy1_mem hy2_mem
        · have ⟨hy2_ne_c, hy2_ne_d⟩ : y₂ ≠ c ∧ y₂ ≠ d := by
            rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hy2_ne_1, hy2_sw⟩
            · exact ⟨hy2_sw, hy2_ne_1⟩
          have hv2 : (cfg'.walkU x₂).vertices = (cfg.walkV y₂).vertices := by
            rw [huv_pair x₂ y₂ hU2, Equiv.swap_apply_of_ne_of_ne hy2_ne_c hy2_ne_d,
              vertices_swapVPrefixes_apply]
            have hy2c' : y₂ ≠ (vCollPair ord cfg hnot).1.1 := hy2_ne_c
            have hy2d' : y₂ ≠ (vCollPair ord cfg hnot).1.2 := hy2_ne_d
            simp only [hy2c', hy2d', ↓reduceIte]
          rw [hv2] at hw'
          have hmax : w ≤ z :=
            (vCollVertex ord cfg hnot).2.2 w ⟨y₂_sw, y₂, Ne.symm hy2_sw, hw2, hw'⟩
          exact hu_at_most_one x₁ x₂ y₁ y₂ hne hU1 hU2 hy1_mem ((le_antisymm hmax hle) ▸ hw')
  rw [PairedPathFamily.isUDisjoint_iff]; intro x₁ x₂ hne
  rcases hU1 : cfg.endU x₁ with α₁ | y₁
  · have hv1 : (cfg'.walkU x₁).vertices = (cfg.walkU x₁).vertices :=
      swapVPrefixes_walkU_vertices_of_inl hsep ord cfg hnot hU1
    rcases hU2 : cfg.endU x₂ with α₂ | y₂
    · have hv2 : (cfg'.walkU x₂).vertices = (cfg.walkU x₂).vertices :=
        swapVPrefixes_walkU_vertices_of_inl hsep ord cfg hnot hU2
      rw [areVertexDisjoint_iff, hv1, hv2]; exact areVertexDisjoint_iff.mp (hU' hne)
    · rw [areVertexDisjoint_iff]; intro w hw1 hw2
      rw [huv_pair x₂ y₂ hU2, vertices_swapVPrefixes_apply] at hw2
      change w ∈ (if Equiv.swap c d y₂ = (vCollPair ord cfg hnot).1.1 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1).vertices
        else if Equiv.swap c d y₂ = (vCollPair ord cfg hnot).1.2 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1).vertices
        else (cfg.walkV (Equiv.swap c d y₂)).vertices) at hw2
      split_ifs at hw2 with hsc hsd
      · rw [mem_vertices_spliceWalk] at hw2
        rcases hw2 with hp | hs
        · have hwd : w ∈ (cfg.walkV d).vertices :=
            splitPrefix_comp_splitSuffix (cfg.walkV d) hzd ▸
              (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
          exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU1 d) w hwd hw1
        · have hwc : w ∈ (cfg.walkV c).vertices :=
            splitPrefix_comp_splitSuffix (cfg.walkV c) hzc ▸
              (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
          exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU1 c) w hwc hw1
      · rw [mem_vertices_spliceWalk] at hw2
        rcases hw2 with hp | hs
        · have hwc : w ∈ (cfg.walkV c).vertices :=
            splitPrefix_comp_splitSuffix (cfg.walkV c) hzc ▸
              (mem_vertices_comp_iff' _ _).mpr (Or.inl hp)
          exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU1 c) w hwc hw1
        · have hwd : w ∈ (cfg.walkV d).vertices :=
            splitPrefix_comp_splitSuffix (cfg.walkV d) hzd ▸
              (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
          exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU1 d) w hwd hw1
      · exact areVertexDisjoint_iff.mp (hV_disj_of_endU_inl hU1 _) w hw2 hw1
  · by_cases hyc : y₁ = c
    · subst hyc
      have hdc : (vCollPair ord cfg hnot).1.2 ≠ (vCollPair ord cfg hnot).1.1 := hcd_ne.symm
      exact hspliced_disj hne hU1 hzc hzd (Equiv.swap_apply_left c d) (Or.inl ⟨rfl, rfl⟩)
        (by rw [vertices_swapVPrefixes_apply]; simp [c, d, hdc])
    · by_cases hyd : y₁ = d
      · subst hyd
        exact hspliced_disj hne hU1 hzd hzc (Equiv.swap_apply_right c d) (Or.inr ⟨rfl, rfl⟩)
          (by rw [vertices_swapVPrefixes_apply]; simp [c, d])
      · rw [areVertexDisjoint_iff, huv_pair x₁ y₁ hU1, Equiv.swap_apply_of_ne_of_ne hyc hyd,
          vertices_swapVPrefixes_apply]
        have hyc' : y₁ ≠ (vCollPair ord cfg hnot).1.1 := hyc
        have hyd' : y₁ ≠ (vCollPair ord cfg hnot).1.2 := hyd
        simp only [hyc', hyd', ↓reduceIte]
        exact areVertexDisjoint_iff.mp (hwalkU_disj_other x₁ y₁ hU1 x₂ hne.symm)

/-- `vCollVertex` and `vCollPair` are invariant under `swapVPrefixes`. -/
theorem vCollVertex_swapVPrefixes [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    let cfg' := swapVPrefixes hsep ord cfg hnot
    ∃ (hnot' : ¬ cfg'.IsVDisjoint),
      (vCollVertex ord cfg' hnot').1 = (vCollVertex ord cfg hnot).1 ∧
      (∀ x : TgtIdx s,
        (vCollVertex ord cfg hnot).1 ∈ (cfg'.walkV x).vertices ↔
          (vCollVertex ord cfg hnot).1 ∈ (cfg.walkV x).vertices) ∧
      (vCollPair ord cfg' hnot').1 = (vCollPair ord cfg hnot).1 := by
  classical
  let _ := ord
  let cfg' := swapVPrefixes hsep ord cfg hnot
  let z := (vCollVertex ord cfg hnot).1
  let c := (vCollPair ord cfg hnot).1.1
  let d := (vCollPair ord cfg hnot).1.2
  have hcd : tgtIdxRevEquivFin s c < tgtIdxRevEquivFin s d := (vCollPair ord cfg hnot).2.1
  have hzc : z ∈ (cfg.walkV c).vertices := (vCollPair ord cfg hnot).2.2.1
  have hzd : z ∈ (cfg.walkV d).vertices := (vCollPair ord cfg hnot).2.2.2.1
  have hmincd : ∀ x : TgtIdx s, z ∈ (cfg.walkV x).vertices →
      x = c ∨ tgtIdxRevEquivFin s d ≤ tgtIdxRevEquivFin s x := (vCollPair ord cfg hnot).2.2.2.2
  have hcd_ne : c ≠ d := fun h ↦ hcd.ne (congrArg _ h)
  have hmem_z : ∀ x : TgtIdx s, z ∈ (cfg'.walkV x).vertices ↔ z ∈ (cfg.walkV x).vertices := by
    intro x; rw [vertices_swapVPrefixes_apply]
    split_ifs with hxc hxd
    · exact iff_of_true (center_mem_spliceWalk _ _ _ _) (hxc ▸ hzc)
    · exact iff_of_true (center_mem_spliceWalk _ _ _ _) (hxd ▸ hzd)
    · rfl
  have hnot' : ¬ cfg'.IsVDisjoint :=
    cfg_hasVCollision_iff.mpr ⟨z, c, d, hcd_ne, (hmem_z c).mpr hzc, (hmem_z d).mpr hzd⟩
  have hmax' : ∀ z' : V, (∃ x₁ x₂ : TgtIdx s, x₁ ≠ x₂ ∧ z' ∈ (cfg'.walkV x₁).vertices ∧
      z' ∈ (cfg'.walkV x₂).vertices) → z' ≤ z := by
    rintro z' ⟨x₁, x₂, hxne, hx1, hx2⟩
    by_cases hz' : z' ≤ z; · exact hz'
    have hlt : z < z' := lt_of_not_ge hz'
    have hsuffix_sub {y : TgtIdx s} (hy : z' ∈ (cfg'.walkV y).vertices) :
        z' ∈ (cfg.walkV y).vertices := by
      rw [vertices_swapVPrefixes_apply] at hy
      change z' ∈ (if y = (vCollPair ord cfg hnot).1.1 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1).vertices
        else if y = (vCollPair ord cfg hnot).1.2 then
          (spliceWalk (cfg.walkV (vCollPair ord cfg hnot).1.1)
            (cfg.walkV (vCollPair ord cfg hnot).1.2)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1).vertices
        else (cfg.walkV y).vertices) at hy
      split_ifs at hy with h1 h2
      · subst h1; rw [mem_vertices_spliceWalk] at hy
        rcases hy with hp | hs
        · exact (not_le_of_gt hlt (ord_le_of_mem_splitPrefix ord hord hzd hp)).elim
        · exact splitPrefix_comp_splitSuffix _ hzc ▸
            (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
      · subst h2; rw [mem_vertices_spliceWalk] at hy
        rcases hy with hp | hs
        · exact (not_le_of_gt hlt (ord_le_of_mem_splitPrefix ord hord hzc hp)).elim
        · exact splitPrefix_comp_splitSuffix _ hzd ▸
            (mem_vertices_comp_iff' _ _).mpr (Or.inr hs)
      · exact hy
    exact (not_le_of_gt hlt ((vCollVertex ord cfg hnot).2.2 z'
      ⟨x₁, x₂, hxne, hsuffix_sub hx1, hsuffix_sub hx2⟩)).elim
  have hz_eq : (vCollVertex ord cfg' hnot').1 = z :=
    le_antisymm (hmax' _ (vCollVertex ord cfg' hnot').2.1)
      ((vCollVertex ord cfg' hnot').2.2 z ⟨c, d, hcd_ne, (hmem_z c).mpr hzc, (hmem_z d).mpr hzd⟩)
  refine ⟨hnot', hz_eq, hmem_z, ?_⟩
  exact vCollPair_unique ord cfg' hnot' hcd
    (hz_eq ▸ (hmem_z c).mpr hzc) (hz_eq ▸ (hmem_z d).mpr hzd)
    fun x hx ↦ hmincd x ((hmem_z x).mp (hz_eq ▸ hx))

private lemma swapVPrefixes_swapVPrefixes [Finite V] (hD : D.IsAcyclic)
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    ∃ (hnot' : ¬ (swapVPrefixes hsep ord cfg hnot).IsVDisjoint),
      swapVPrefixes hsep ord (swapVPrefixes hsep ord cfg hnot) hnot' = cfg := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let cfg' := swapVPrefixes hsep ord cfg hnot
  obtain ⟨hnot', hz_eq, _, hp_eq⟩ := vCollVertex_swapVPrefixes hsep ord hord cfg hnot
  refine ⟨hnot', ?_⟩
  let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
  let c' := (vCollPair ord cfg' hnot').1.1; let d' := (vCollPair ord cfg' hnot').1.2
  have hc' : c' = c := congrArg Prod.fst hp_eq
  have hd' : d' = d := congrArg Prod.snd hp_eq
  have hπ : (swapVPrefixes hsep ord cfg' hnot').π = cfg.π := by
    rw [swapVPrefixes_π, swapVPrefixes_π]
    rw [show (vCollPair ord cfg' hnot').1.1 = (vCollPair ord cfg hnot).1.1 from hc',
      show (vCollPair ord cfg' hnot').1.2 = (vCollPair ord cfg hnot).1.2 from hd',
      Matrix.OneFactor.swapVertices_involutive]
  have hsV : (swapVPrefixes hsep ord cfg' hnot').startV = cfg.startV := by
    ext x
    rw [swapVPrefixes_startV]
    have hsw : Equiv.swap c d (Equiv.swap c' d' x) = x := by
      rw [hc', hd', Equiv.swap_apply_self]
    have hcongr : ∀ (y : TgtIdx s) (hy : y = x)
        (h₁ : y.1 = (Equiv.swap c' d' x).1 ∨ ¬ (cfg.startV y).isLeft)
        (t' : Fin (q (Equiv.swap c' d' x).1) ⊕ SrcIdx r)
        (ht' : t' = swapIdxSum (cfg.startV y) h₁)
        (h₂ : (Equiv.swap c' d' x).1 = x.1 ∨ ¬ t'.isLeft),
        swapIdxSum t' h₂ = cfg.startV x := by
      rintro y rfl h₁ t' rfl h₂; exact swapIdxSum_swapIdxSum _ h₁ h₂
    exact hcongr (Equiv.swap c d (Equiv.swap c' d' x)) hsw _ _
      (swapVPrefixes_startV hsep ord cfg hnot (Equiv.swap c' d' x)) _
  have heU : (swapVPrefixes hsep ord cfg' hnot').endU = cfg.endU := by
    ext a; rw [swapVPrefixes_endU, swapVPrefixes_endU]
    rcases cfg.endU a with α | y
    · rfl
    · simp only [Sum.map_inr]; congr 1
      dsimp only [c, d, c', d'] at hc' hd'
      rw [hc', hd', Equiv.swap_apply_self]
  refine PairedPathFamily.ext_of_unmatchedU hπ heU hsV (fun a ha ↦ ?_) (fun x ↦ ?_)
  · have ha0 : (cfg.endU a).isLeft := heU ▸ ha
    obtain ⟨α, hUa⟩ := exists_inl_of_isLeft ha0
    have hUa' : cfg'.endU a = .inl α := by rw [swapVPrefixes_endU, hUa]; rfl
    exact (swapVPrefixes_walkU_heq_of_inl hsep ord cfg' hnot' hUa').trans
      (swapVPrefixes_walkU_heq_of_inl hsep ord cfg hnot hUa)
  · have hsrc (y : TgtIdx s) :
        (cfg'.startV y).elim (J y.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) =
          (cfg.startV (Equiv.swap c d y)).elim (J (Equiv.swap c d y).1)
            fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2 := by
      rw [show cfg'.startV y = _ from swapVPrefixes_startV hsep ord cfg hnot y]
      exact elim_swapIdxSum J (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) _ _
    have hCD : (cfg'.startV c').elim (J c'.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) =
        (cfg.startV d).elim (J d.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) := by
      rw [hsrc c', hc', Equiv.swap_apply_left]
    have hDC : (cfg'.startV d').elim (J d'.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) =
        (cfg.startV c).elim (J c.1) (fun a₀ : SrcIdx r ↦ u a₀.1 a₀.2) := by
      rw [hsrc d', hd', Equiv.swap_apply_right]
    have hvC : v c'.1 c'.2 = v c.1 c.2 := congrArg (fun y : TgtIdx s ↦ v y.1 y.2) hc'
    have hvD : v d'.1 d'.2 = v d.1 d.2 := congrArg (fun y : TgtIdx s ↦ v y.1 y.2) hd'
    have hwC : HEq (cfg'.walkV c') (spliceWalk (cfg.walkV d) (cfg.walkV c)
        (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1) :=
      (heq_app cfg'.walkV hc').trans (swapVPrefixes_walkV_heq_left hsep ord cfg hnot)
    have hwD : HEq (cfg'.walkV d') (spliceWalk (cfg.walkV c) (cfg.walkV d)
        (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1) :=
      (heq_app cfg'.walkV hd').trans (swapVPrefixes_walkV_heq_right hsep ord cfg hnot)
    by_cases hxc : x = c
    · have hxc' : x = c' := hxc.trans hc'.symm
      have hw_out := (heq_app (swapVPrefixes hsep ord cfg' hnot').walkV hxc').trans
        (swapVPrefixes_walkV_heq_left hsep ord cfg' hnot')
      have hsp := spliceWalk_heq_all hz_eq hDC hvD hCD hvC (cfg'.walkV d')
        (spliceWalk (cfg.walkV c) (cfg.walkV d)
          (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1)
        (cfg'.walkV c')
        (spliceWalk (cfg.walkV d) (cfg.walkV c)
          (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1)
        (vCollPair ord cfg' hnot').2.2.2.1 (center_mem_spliceWalk _ _ _ _)
        (vCollPair ord cfg' hnot').2.2.1 (center_mem_spliceWalk _ _ _ _) hwD hwC
      have hinv := heq_of_eq (spliceWalk_involutive hQ (cfg.walkV c) (cfg.walkV d)
        (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1
        (center_mem_spliceWalk _ _ _ _) (center_mem_spliceWalk _ _ _ _))
      exact (hw_out.trans hsp).trans (hinv.trans (heq_app cfg.walkV hxc.symm))
    · by_cases hxd : x = d
      · have hxd' : x = d' := hxd.trans hd'.symm
        have hw_out := (heq_app (swapVPrefixes hsep ord cfg' hnot').walkV hxd').trans
          (swapVPrefixes_walkV_heq_right hsep ord cfg' hnot')
        have hsp := spliceWalk_heq_all hz_eq hCD hvC hDC hvD (cfg'.walkV c')
          (spliceWalk (cfg.walkV d) (cfg.walkV c)
            (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1)
          (cfg'.walkV d')
          (spliceWalk (cfg.walkV c) (cfg.walkV d)
            (vCollPair ord cfg hnot).2.2.1 (vCollPair ord cfg hnot).2.2.2.1)
          (vCollPair ord cfg' hnot').2.2.1 (center_mem_spliceWalk _ _ _ _)
          (vCollPair ord cfg' hnot').2.2.2.1 (center_mem_spliceWalk _ _ _ _) hwC hwD
        have hinv := heq_of_eq (spliceWalk_involutive hQ (cfg.walkV d) (cfg.walkV c)
          (vCollPair ord cfg hnot).2.2.2.1 (vCollPair ord cfg hnot).2.2.1
          (center_mem_spliceWalk _ _ _ _) (center_mem_spliceWalk _ _ _ _))
        exact (hw_out.trans hsp).trans (hinv.trans (heq_app cfg.walkV hxd.symm))
      · have hxnc' : x ≠ c' := fun h ↦ hxc (h.trans hc')
        have hxnd' : x ≠ d' := fun h ↦ hxd (h.trans hd')
        exact (swapVPrefixes_walkV_heq_of_ne hsep ord cfg' hnot' hxnc' hxnd').trans
          (swapVPrefixes_walkV_heq_of_ne hsep ord cfg hnot hxc hxd)

private lemma sign_swapVPrefixes [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsVDisjoint) :
    (swapVPrefixes hsep ord cfg hnot).sign = -cfg.sign := by
  classical
  let e := pfaffianIdxEquiv r s heven
  let cfg' := swapVPrefixes hsep ord cfg hnot
  let c := (vCollPair ord cfg hnot).1.1; let d := (vCollPair ord cfg hnot).1.2
  have hcd : tgtIdxRevEquivFin s c < tgtIdxRevEquivFin s d := (vCollPair ord cfg hnot).2.1
  have hcd_lt : e (.inr c) < e (.inr d) :=
    (pfaffianIdxEquiv_inr_lt_inr_iff (r := r) (s := s) (heven := heven)).mpr
      ((tgtIdxRevEquivFin_lt_iff s).mp hcd)
  have hzc := (vCollPair ord cfg hnot).2.2.1
  have hzd := (vCollPair ord cfg hnot).2.2.2.1
  have hπ' : cfg'.π = cfg.π.swapVertices (e (.inr c)) (e (.inr d)) := swapVPrefixes_π _ _ _ _
  have hstartV_inl_of {x y : TgtIdx s} (hsw : Equiv.swap c d x = y) (hl : y.1 = x.1)
      {γ : Fin (q y.1)} (hV : cfg.startV y = .inl γ) :
      cfg'.startV x = .inl (Fin.cast (congrArg q hl) γ) := by
    subst y
    rw [show cfg'.startV x = _ from swapVPrefixes_startV hsep ord cfg hnot x]
    have haux : ∀ (t : Fin (q (Equiv.swap c d x).1) ⊕ SrcIdx r)
        (ht : (Equiv.swap c d x).1 = x.1 ∨ ¬ t.isLeft),
        t = .inl γ → swapIdxSum t ht = .inl (Fin.cast (congrArg q hl) γ) := by
      rintro (γ₀ | a) ht heq
      · cases Sum.inl.inj heq; simp only [swapIdxSum_inl]
      · exact absurd heq Sum.inr_ne_inl
    exact haux (cfg.startV (Equiv.swap c d x)) _ hV
  have hstartV_inr_of {x y : TgtIdx s} (hsw : Equiv.swap c d x = y) {a : SrcIdx r}
      (hV : cfg.startV y = .inr a) : cfg'.startV x = .inr a := by
    subst y
    rw [show cfg'.startV x = _ from swapVPrefixes_startV hsep ord cfg hnot x]
    have haux : ∀ (t : Fin (q (Equiv.swap c d x).1) ⊕ SrcIdx r)
        (ht : (Equiv.swap c d x).1 = x.1 ∨ ¬ t.isLeft), t = .inr a → swapIdxSum t ht = .inr a := by
      rintro (γ₀ | a₀) ht heq
      · exact absurd heq Sum.inl_ne_inr
      · cases Sum.inr.inj heq; rfl
    exact haux (cfg.startV (Equiv.swap c d x)) _ hV
  by_cases hpair : cfg.π (e (.inr c)) = e (.inr d)
  · have hblk_cd : c.1 = d.1 := (isAdmissibleOneFactor_iff.mp cfg.adm).2 c d hpair
    have hπ_eq : cfg'.π = cfg.π := by rw [hπ', swapVertices_eq_self_of_apply_eq cfg.π hpair]
    have hLc : (cfg.startV c).isLeft := cfg.startV_isLeft_of_inr_pair hpair
    have hLd : (cfg.startV d).isLeft := cfg.startV_isLeft_of_inr_pair (cfg.π.apply_eq_iff.mp hpair)
    obtain ⟨α, hVc⟩ := exists_inl_of_isLeft hLc
    obtain ⟨β, hVd⟩ := exists_inl_of_isLeft hLd
    have hVc' : cfg'.startV c = .inl (Fin.cast (congrArg q hblk_cd.symm) β) :=
      hstartV_inl_of (Equiv.swap_apply_left c d) hblk_cd.symm hVd
    have hVd' : cfg'.startV d = .inl (Fin.cast (congrArg q hblk_cd) α) :=
      hstartV_inl_of (Equiv.swap_apply_right c d) hblk_cd hVc
    have hpt : ∀ arc ∈ cfg.π.arcSet, arc ≠ (e (.inr c), e (.inr d)) →
        cfg'.arcSign arc = cfg.arcSign arc := by
      intro ⟨p₁, p₂⟩ hp hne
      obtain ⟨x₁, hx₁⟩ := e.surjective p₁; obtain ⟨x₂, hx₂⟩ := e.surjective p₂
      subst hx₁; subst hx₂
      rcases x₁ with a₁ | x₁ <;> rcases x₂ with a₂ | x₂
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inl]
        split_ifs with hk; swap; · rfl
        rw [swapVPrefixes_endU, swapVPrefixes_endU]
        rcases cfg.endU a₁ with α₁ | y₁ <;> rcases cfg.endU a₂ with α₂ | y₂ <;> rfl
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inr]
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inr_inl]
      · dsimp only [e]; simp only [PairedPathFamily.arcSign_inr_inr]
        have hx1_ne_c : x₁ ≠ c := fun h ↦ by
          subst h; apply hne; ext
          · rfl
          · rw [← (Matrix.OneFactor.mem_arcSet.mp hp).2, hpair]
        have hx1_ne_d : x₁ ≠ d := fun h ↦ by
          subst h; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp hp
          dsimp only at hlt hπ
          rw [← hπ, cfg.π.apply_eq_iff.mp hpair] at hlt; exact lt_asymm hcd_lt hlt
        have hx2_ne_c : x₂ ≠ c := fun h ↦ by
          subst h; obtain ⟨hlt, hπ⟩ := Matrix.OneFactor.mem_arcSet.mp hp
          have := cfg.π.apply_eq_iff.mp hπ; rw [hpair] at this; exact lt_asymm hcd_lt (this ▸ hlt)
        have hx2_ne_d : x₂ ≠ d := fun h ↦ by
          subst h; apply hne; ext
          · have := (Matrix.OneFactor.mem_arcSet.mp hp).2
            rw [← cfg.π.apply_eq_iff.mp this, cfg.π.apply_eq_iff.mp hpair]
          · rfl
        have hstartV_fix (x : TgtIdx s) (hxc : x ≠ c) (hxd : x ≠ d) :
            cfg'.startV x = cfg.startV x := by
          have hsw : Equiv.swap c d x = x := Equiv.swap_apply_of_ne_of_ne hxc hxd
          rcases hVx : cfg.startV x with γ | a
          · exact hstartV_inl_of hsw rfl hVx
          · exact hstartV_inr_of hsw hVx
        rw [hstartV_fix x₁ hx1_ne_c hx1_ne_d, hstartV_fix x₂ hx2_ne_c hx2_ne_d]
    have hmem : (e (.inr c), e (.inr d)) ∈ cfg.π.arcSet :=
      Matrix.OneFactor.mem_arcSet.mpr ⟨hcd_lt, hpair⟩
    have hprod : (∏ arc ∈ cfg'.π.arcSet, cfg'.arcSign arc) =
        -∏ arc ∈ cfg.π.arcSet, cfg.arcSign arc := by
      rw [hπ_eq, ← Finset.mul_prod_erase cfg.π.arcSet cfg'.arcSign hmem,
        ← Finset.mul_prod_erase cfg.π.arcSet cfg.arcSign hmem,
        Finset.prod_congr rfl fun arc harc ↦ hpt arc (Finset.mem_erase.mp harc).2
          (Finset.mem_erase.mp harc).1]
      dsimp only [e]
      simp only [PairedPathFamily.arcSign_inr_inr, hblk_cd, ↓reduceDIte, hVc', hVd', hVc, hVd]
      rw [ordSign_cast_left hblk_cd.symm hblk_cd hblk_cd.symm hblk_cd β α,
        ordSign_swap_cast_right hblk_cd α β]
      ring
    change cfg'.sign = -cfg.sign
    rw [PairedPathFamily.sign_def, PairedPathFamily.sign_def, hprod, hπ_eq]; ring
  · have hsign_π : (Matrix.oneFactorSign cfg'.π : ℤ) =
        (-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inr c)) (e (.inr d))) *
          (Matrix.oneFactorSign cfg.π : ℤ) := by
      rw [hπ', oneFactorSign_swapVertices_exact cfg.π hcd_lt hpair]
      simp [Units.val_mul, Units.val_pow_eq_pow_val]
    let sw := Equiv.swap (e (.inr c)) (e (.inr d))
    have hsw_inr (x : TgtIdx s) : sw (e (.inr x)) = e (.inr (Equiv.swap c d x)) := by
      by_cases h1 : x = c; · subst h1; simp [sw]
      by_cases h2 : x = d; · subst h2; simp [sw]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (Sum.inr.inj (e.injective h))) (fun h ↦ h2 (Sum.inr.inj (e.injective h)))]
    have hsw_inl (a : SrcIdx r) : sw (e (.inl a)) = e (.inl a) :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inl_ne_inr (e.injective h))
        (fun h ↦ Sum.inl_ne_inr (e.injective h))
    have hprod : (∏ q ∈ cfg'.π.arcSet, cfg'.arcSign q) =
        (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inr c)) (e (.inr d)) *
          ∏ p ∈ cfg.π.arcSet, cfg.arcSign p := by
      rw [hπ']
      refine prod_arcSet_swapVertices_sign cfg.π hcd_lt hpair cfg.arcSign cfg'.arcSign ?_
      intro ⟨p₁, p₂⟩ hp
      obtain ⟨hlt, hπp⟩ := Matrix.OneFactor.mem_arcSet.mp hp
      obtain ⟨x₁, rfl⟩ := e.surjective p₁; obtain ⟨x₂, rfl⟩ := e.surjective p₂
      dsimp only
      rcases x₁ with a₁ | x₁ <;> rcases x₂ with a₂ | x₂
      · rw [hsw_inl, hsw_inl]
        simp only [hlt, ↓reduceIte, not_lt_of_gt hlt, one_mul]
        dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inl]
        split_ifs with hk; swap; · rfl
        rw [swapVPrefixes_endU, swapVPrefixes_endU]
        rcases cfg.endU a₁ with α₁ | c₁ <;> rcases cfg.endU a₂ with α₂ | c₂ <;> rfl
      · rw [hsw_inl, hsw_inr]
        have hlt1 : e (.inl a₁) < e (.inr (Equiv.swap c d x₂)) :=
          pfaffianIdxEquiv_inl_lt_inr _ _ _ _ _
        have hnot_lt : ¬ e (.inr (Equiv.swap c d x₂)) < e (.inl a₁) :=
          not_pfaffianIdxEquiv_inr_lt_inl _ _ _ _ _
        simp only [hlt1, ↓reduceIte, hnot_lt, one_mul]
        dsimp only [e]; simp only [PairedPathFamily.arcSign_inl_inr]
      · exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven x₁ a₂ hlt).elim
      · rw [hsw_inr, hsw_inr]
        have hblk : x₁.1 = x₂.1 := (isAdmissibleOneFactor_iff.mp cfg.adm).2 x₁ x₂ hπp
        have hL1 : (cfg.startV x₁).isLeft := cfg.startV_isLeft_of_inr_pair hπp
        have hL2 : (cfg.startV x₂).isLeft :=
          cfg.startV_isLeft_of_inr_pair (cfg.π.apply_eq_iff.mp hπp)
        obtain ⟨β₁, hV1⟩ := exists_inl_of_isLeft hL1
        obtain ⟨β₂, hV2⟩ := exists_inl_of_isLeft hL2
        let x₁' := Equiv.swap c d x₁; let x₂' := Equiv.swap c d x₂
        have hsame (x : TgtIdx s) (hzx : (cfg.startV x).isLeft) : x.1 = (Equiv.swap c d x).1 := by
          by_cases h1 : x = c
          · subst h1; rw [Equiv.swap_apply_left]
            exact vColl_same_block_of_startV_isLeft hsep hzc hzd hzx
          · by_cases h2 : x = d
            · subst h2; rw [Equiv.swap_apply_right]
              exact vColl_same_block_of_startV_isLeft hsep hzd hzc hzx
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hl1 : x₁.1 = x₁'.1 := hsame x₁ hL1
        have hl2 : x₂.1 = x₂'.1 := hsame x₂ hL2
        have hblk' : x₁'.1 = x₂'.1 := hl1.symm.trans (hblk.trans hl2)
        have hV1' : cfg'.startV x₁' = .inl (Fin.cast (congrArg q hl1) β₁) :=
          hstartV_inl_of (Equiv.swap_apply_self c d x₁) hl1 hV1
        have hV2' : cfg'.startV x₂' = .inl (Fin.cast (congrArg q hl2) β₂) :=
          hstartV_inl_of (Equiv.swap_apply_self c d x₂) hl2 hV2
        have hne_sw : e (.inr x₁') ≠ e (.inr x₂') :=
          fun h ↦ hlt.ne (sw.injective (hsw_inr x₁ ▸ hsw_inr x₂ ▸ h))
        by_cases hlt' : e (.inr x₁') < e (.inr x₂')
        · have hnot' : ¬ e (.inr x₂') < e (.inr x₁') := not_lt_of_gt hlt'
          rw [ite_eq_left hlt', ite_eq_right hnot', one_mul]
          change cfg'.arcSign (e (.inr x₁'), e (.inr x₂')) = cfg.arcSign (e (.inr x₁), e (.inr x₂))
          dsimp only [e]
          simp only [PairedPathFamily.arcSign_inr_inr, hblk, hblk', ↓reduceDIte, hV1, hV2,
            hV1', hV2']
          exact ordSign_cast_left hl1 hl2 hblk hblk' β₁ β₂
        · have hflip' : e (.inr x₂') < e (.inr x₁') :=
            lt_of_le_of_ne (not_lt.mp hlt') hne_sw.symm
          rw [ite_eq_right hlt', ite_eq_left hflip']
          change cfg'.arcSign (e (.inr x₂'), e (.inr x₁')) =
            (-1 : ℤ) * cfg.arcSign (e (.inr x₁), e (.inr x₂))
          dsimp only [e]
          simp only [PairedPathFamily.arcSign_inr_inr, hblk, hblk'.symm, ↓reduceDIte, hV1,
            hV2, hV1', hV2']
          rw [ordSign_cast_left hl2 hl1 hblk.symm hblk'.symm β₂ β₁,
            ordSign_swap_cast_right hblk β₁ β₂]
          ring
    change cfg'.sign = -cfg.sign
    rw [PairedPathFamily.sign_def, PairedPathFamily.sign_def, hsign_π, hprod]
    have hpow : (-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inr c)) (e (.inr d))) *
        (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inr c)) (e (.inr d)) = -1 := by
      rw [← pow_add, show 1 + betweenPairCount cfg.π (e (.inr c)) (e (.inr d)) +
        betweenPairCount cfg.π (e (.inr c)) (e (.inr d)) =
        1 + 2 * betweenPairCount cfg.π (e (.inr c)) (e (.inr d)) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one]
    calc _ = ((-1 : ℤ) ^ (1 + betweenPairCount cfg.π (e (.inr c)) (e (.inr d))) *
          (-1 : ℤ) ^ betweenPairCount cfg.π (e (.inr c)) (e (.inr d))) *
          ((Matrix.oneFactorSign cfg.π : ℤ) * ∏ p ∈ cfg.π.arcSet, cfg.arcSign p) := by ring
      _ = -((Matrix.oneFactorSign cfg.π : ℤ) *
            ∏ p ∈ cfg.π.arcSet, cfg.arcSign p) := by rw [hpow]; ring

/-! ### 3. Combined Two-Stage Involution and Weighted Sum Cancellation -/

/-- Two-stage sign-reversing involution on `PairedPathFamily`: Stage 1 (`swapUTails`) resolves
`u`-walk intersections; once `IsUDisjoint`, Stage 2 (`swapVPrefixes`) resolves `v`-walk
intersections; fixed on `IsAllDisjoint`. -/
noncomputable def blockPathInvolution [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) :
    PairedPathFamily D u v I J heven := by
  classical
  exact if hU : ¬ cfg.IsUDisjoint then swapUTails hsep ord cfg hU
    else if hV : ¬ cfg.IsVDisjoint then swapVPrefixes hsep ord cfg hV
    else cfg

private lemma blockPathInvolution_of_not_u [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hU : ¬ cfg.IsUDisjoint) :
    blockPathInvolution hsep ord cfg = swapUTails hsep ord cfg hU := by
  classical
  unfold blockPathInvolution
  split_ifs; rfl

private lemma blockPathInvolution_of_u_not_v [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven)
    (hU : cfg.IsUDisjoint) (hV : ¬ cfg.IsVDisjoint) :
    blockPathInvolution hsep ord cfg = swapVPrefixes hsep ord cfg hV := by
  classical
  unfold blockPathInvolution
  split_ifs; rfl

private lemma blockPathInvolution_of_all [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (cfg : PairedPathFamily D u v I J heven) (hAll : cfg.IsAllDisjoint) :
    blockPathInvolution hsep ord cfg = cfg := by
  classical
  obtain ⟨hU, hV⟩ := PairedPathFamily.isAllDisjoint_iff.mp hAll
  unfold blockPathInvolution
  split_ifs; rfl

/-- `blockPathInvolution` is an involution whenever `ord` respects `D.Adj`. -/
theorem blockPathInvolution_involutive [Finite V] (hD : D.IsAcyclic)
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) :
    blockPathInvolution hsep ord (blockPathInvolution hsep ord cfg) = cfg := by
  classical
  by_cases hU : ¬ cfg.IsUDisjoint
  · obtain ⟨hU', hid⟩ := swapUTails_swapUTails hD hsep ord hord cfg hU
    rw [blockPathInvolution_of_not_u hsep ord cfg hU,
      blockPathInvolution_of_not_u hsep ord _ hU', hid]
  · by_cases hV : ¬ cfg.IsVDisjoint
    · have hU' : (swapVPrefixes hsep ord cfg hV).IsUDisjoint :=
        isUDisjoint_swapVPrefixes hsep ord hord cfg (not_not.mp hU) hV
      obtain ⟨hV', hid⟩ := swapVPrefixes_swapVPrefixes hD hsep ord hord cfg hV
      rw [blockPathInvolution_of_u_not_v hsep ord cfg (not_not.mp hU) hV,
        blockPathInvolution_of_u_not_v hsep ord _ hU' hV', hid]
    · have hAll : cfg.IsAllDisjoint :=
        PairedPathFamily.isAllDisjoint_iff.mpr ⟨not_not.mp hU, not_not.mp hV⟩
      rw [blockPathInvolution_of_all hsep ord cfg hAll,
        blockPathInvolution_of_all hsep ord cfg hAll]

/-- `blockPathInvolution` preserves multiplicative path weight. -/
theorem weight_blockPathInvolution [Finite V] {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) :
    (blockPathInvolution hsep ord cfg).weight w = cfg.weight w := by
  classical
  by_cases hU : ¬ cfg.IsUDisjoint
  · rw [blockPathInvolution_of_not_u hsep ord cfg hU]
    exact weight_swapUTails w hsep ord cfg hU
  · by_cases hV : ¬ cfg.IsVDisjoint
    · rw [blockPathInvolution_of_u_not_v hsep ord cfg (not_not.mp hU) hV]
      exact weight_swapVPrefixes w hsep ord cfg hV
    · rw [blockPathInvolution_of_all hsep ord cfg
        (PairedPathFamily.isAllDisjoint_iff.mpr ⟨not_not.mp hU, not_not.mp hV⟩)]

/-- `blockPathInvolution` negates `cfg.sign` whenever `¬ cfg.IsAllDisjoint`. -/
theorem sign_blockPathInvolution_of_not_isAllDisjoint [Finite V]
    (hsep : IsBlockDSeparated D u v I J) (ord : LinearOrder V)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsAllDisjoint) :
    (blockPathInvolution hsep ord cfg).sign = -cfg.sign := by
  classical
  by_cases hU : ¬ cfg.IsUDisjoint
  · rw [blockPathInvolution_of_not_u hsep ord cfg hU]; exact sign_swapUTails hsep ord cfg hU
  · have hV : ¬ cfg.IsVDisjoint := fun h ↦
      hnot (PairedPathFamily.isAllDisjoint_iff.mpr ⟨not_not.mp hU, h⟩)
    rw [blockPathInvolution_of_u_not_v hsep ord cfg (not_not.mp hU) hV]
    exact sign_swapVPrefixes hsep ord cfg hV

/-- `blockPathInvolution` preserves non-disjointness (`¬ IsAllDisjoint`). -/
theorem not_isAllDisjoint_blockPathInvolution [Finite V] (hsep : IsBlockDSeparated D u v I J)
    (ord : LinearOrder V) (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y)
    (cfg : PairedPathFamily D u v I J heven) (hnot : ¬ cfg.IsAllDisjoint) :
    ¬ (blockPathInvolution hsep ord cfg).IsAllDisjoint := by
  classical
  by_cases hU : ¬ cfg.IsUDisjoint
  · obtain ⟨hU', _⟩ := uCollVertex_swapUTails hsep ord hord cfg hU
    rw [blockPathInvolution_of_not_u hsep ord cfg hU]
    exact fun h ↦ hU' (PairedPathFamily.isAllDisjoint_iff.mp h).1
  · have hV : ¬ cfg.IsVDisjoint := fun h ↦
      hnot (PairedPathFamily.isAllDisjoint_iff.mpr ⟨not_not.mp hU, h⟩)
    obtain ⟨hV', _⟩ := vCollVertex_swapVPrefixes hsep ord hord cfg hV
    rw [blockPathInvolution_of_u_not_v hsep ord cfg (not_not.mp hU) hV]
    exact fun h ↦ hV' (PairedPathFamily.isAllDisjoint_iff.mp h).2

/-- **Sign-Reversing Cancellation Theorem (Section 5).** Under `IsBlockDSeparated`,
the signed sum over all `PairedPathFamily` configurations equals the sum restricted to
`cfg.IsAllDisjoint` configurations. -/
theorem sum_pairedPathFamily_eq_sum_isAllDisjoint [Finite V] (hD : D.IsAcyclic)
    (hsep : IsBlockDSeparated D u v I J) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) [Fintype (PairedPathFamily D u v I J heven)]
    [DecidablePred (fun cfg : PairedPathFamily D u v I J heven ↦ cfg.IsAllDisjoint)] :
    (∑ cfg : PairedPathFamily D u v I J heven, (cfg.sign : R) * cfg.weight w) =
      ∑ cfg : PairedPathFamily D u v I J heven with cfg.IsAllDisjoint,
        (cfg.sign : R) * cfg.weight w := by
  obtain ⟨ord, hord⟩ := exists_topological_linearOrder hD
  have hsplit : (∑ cfg : PairedPathFamily D u v I J heven, (cfg.sign : R) * cfg.weight w) =
      (∑ cfg : PairedPathFamily D u v I J heven with cfg.IsAllDisjoint,
          (cfg.sign : R) * cfg.weight w) +
        ∑ cfg : PairedPathFamily D u v I J heven with ¬ cfg.IsAllDisjoint,
          (cfg.sign : R) * cfg.weight w :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun cfg : PairedPathFamily D u v I J heven ↦ cfg.IsAllDisjoint)
      (fun cfg ↦ (cfg.sign : R) * cfg.weight w)).symm
  have hcancel : (∑ cfg : PairedPathFamily D u v I J heven with ¬ cfg.IsAllDisjoint,
      (cfg.sign : R) * cfg.weight w) = 0 := by
    refine Finset.sum_involution
      (fun (cfg : PairedPathFamily D u v I J heven) _ ↦ blockPathInvolution hsep ord cfg)
      (fun cfg hcfg ↦ ?_) (fun cfg hcfg hne ↦ ?_) (fun cfg hcfg ↦ ?_) (fun cfg _ ↦ ?_)
    · have hnot : ¬ cfg.IsAllDisjoint := (Finset.mem_filter.mp hcfg).2
      rw [sign_blockPathInvolution_of_not_isAllDisjoint hsep ord cfg hnot,
        weight_blockPathInvolution w hsep ord cfg]
      push_cast; ring
    · have hnot : ¬ cfg.IsAllDisjoint := (Finset.mem_filter.mp hcfg).2
      have hsig : cfg.sign ≠ 0 := fun hz ↦ hne (by rw [hz, Int.cast_zero, zero_mul])
      intro heq
      have hs := congrArg PairedPathFamily.sign heq
      rw [sign_blockPathInvolution_of_not_isAllDisjoint hsep ord cfg hnot] at hs
      omega
    · have hnot : ¬ cfg.IsAllDisjoint := (Finset.mem_filter.mp hcfg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_isAllDisjoint_blockPathInvolution hsep ord hord cfg hnot⟩
    · exact blockPathInvolution_involutive hD hsep ord hord cfg
  rw [hsplit, hcancel, add_zero]

end BlockPathInvolution

end PathPfaffians
end Papers.arxiv_2404_00281
