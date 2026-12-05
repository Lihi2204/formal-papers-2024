/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.BlockPfaffianExpansion
public import Papers.arxiv_2404_00281.BlockPathContinuity

/-!
# Multi-Block Pfaffian Theorem

Completes the formalization of Section 5 (`\label{sec5}`, Theorem `\label{pf2}`,
`stembridge_Mar29.tex`, lines 971–1095) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281v1`):

1. **Block-wise crossing-number factorization (`∑ π ∈ Λ_P, sgn(π) = 1`)**:
   Under `IsBlockDCompatible`, any admissible 1-factor `π` whose `u`-`v` pairings match a
   `MultiBlockPathFamily` splits into intra-block 1-factors on the unmatched vertices of each
   block, and its crossing number decomposes additively across those blocks. Summing over all
   compatible 1-factors and applying `Matrix.pfaffian_upperOnesAlt` yields `1`.
2. **Main Multi-Block Pfaffian Theorem**:
   `pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF` (and `_root_.Matrix.pfaffian` variant
   `blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF`) equates the Pfaffian of
   `blockPfaffianMatrix` with `multiBlockPathGF`, accompanied by the non-vacuous `Fin 4` witness
   `multiBlockPathGF_fin_four_witness`.

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
Errata note (`arXiv:2404.00281v1`): lines 946–970 and 1008–1028 swap `I`/`J` relative to Sections
3–4 and lines 1004, 1039–1091, and line 1023 omits the reversal `s_l + 1 - k`.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

section MultiBlockPfaffian

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
  {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}

/-- Over any commutative ring `R`, the signed sum of all 1-factors on `Fin (2 * d)` equals `1`. -/
theorem sum_oneFactorSign_eq_one {R : Type*} [CommRing R] (d : ℕ) :
    (∑ π : Matrix.OneFactor d, (Matrix.oneFactorSign π : R)) = 1 := by
  have h1 := PaperLib.Matrix.pfaffian_upperOnesAlt R d
  rw [← Matrix.IsAlternating.oneFactorPfaffian_eq_pfaffian, Matrix.oneFactorPfaffian_def] at h1
  refine Eq.trans (Finset.sum_congr rfl fun π _ ↦ ?_) h1
  rw [Finset.prod_eq_one fun p hp ↦ PaperLib.Matrix.upperOnesAlt_apply_of_lt R
    (Matrix.OneFactor.mem_arcSet.mp hp).1, mul_one]

private def uUnmatched (P : MultiBlockPathFamily D u v I J) (k : Fin m) : Finset (Fin (r k)) :=
  Finset.univ.filter fun i : Fin (r k) ↦ (P.endU ⟨k, i⟩).isLeft

private def vUnmatched (P : MultiBlockPathFamily D u v I J) (l : Fin n) : Finset (Fin (s l)) :=
  Finset.univ.filter fun j : Fin (s l) ↦ (P.startV ⟨l, j⟩).isLeft

private lemma uUnmatched_card_eq (P : MultiBlockPathFamily D u v I J) (k : Fin m) :
    (uUnmatched P k).card = 2 * ((uUnmatched P k).card / 2) := by
  obtain ⟨t, ht⟩ := P.even_unmatchedU k; unfold uUnmatched; omega

private lemma vUnmatched_card_eq (P : MultiBlockPathFamily D u v I J) (l : Fin n) :
    (vUnmatched P l).card = 2 * ((vUnmatched P l).card / 2) := by
  obtain ⟨t, ht⟩ := P.even_unmatchedV l; unfold vUnmatched; omega

private abbrev CompatibleFiber (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) : Type :=
  {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π ∧
    ∀ a c, uvPaired r s heven π a c ↔ P.endU a = .inr c}

private noncomputable def isoU (P : MultiBlockPathFamily D u v I J) (k : Fin m) :
    Fin (2 * ((uUnmatched P k).card / 2)) ≃o uUnmatched P k :=
  (uUnmatched P k).orderIsoOfFin (uUnmatched_card_eq P k)

private noncomputable def isoV (P : MultiBlockPathFamily D u v I J) (l : Fin n) :
    Fin (2 * ((vUnmatched P l).card / 2)) ≃o vUnmatched P l :=
  (vUnmatched P l).orderIsoOfFin (vUnmatched_card_eq P l)

private noncomputable def mapU (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (k : Fin m)
    (t : Fin (2 * ((uUnmatched P k).card / 2))) : Fin (2 * M) :=
  pfaffianIdxEquiv r s heven (.inl ⟨k, (isoU P k t).1⟩)

private noncomputable def mapV (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (l : Fin n)
    (t : Fin (2 * ((vUnmatched P l).card / 2))) : Fin (2 * M) :=
  pfaffianIdxEquiv r s heven (.inr ⟨l, (isoV P l t.rev).1⟩)

private lemma mapU_strictMono (P : MultiBlockPathFamily D u v I J) (k : Fin m) :
    StrictMono (mapU P heven k) := fun _ _ hlt ↦ by
  rw [mapU, mapU, pfaffianIdxEquiv_inl_lt_inl_iff]
  exact Or.inr ⟨rfl, (isoU P k).strictMono hlt⟩

private lemma mapV_strictMono (P : MultiBlockPathFamily D u v I J) (l : Fin n) :
    StrictMono (mapV P heven l) := fun _ _ hlt ↦ by
  rw [mapV, mapV, pfaffianIdxEquiv_inr_lt_inr_iff]
  exact Or.inr ⟨rfl, (isoV P l).strictMono (Fin.rev_lt_rev.mpr hlt)⟩

private lemma mapU_injective (P : MultiBlockPathFamily D u v I J)
    {k₁ k₂ : Fin m} {t₁ t₂} (h : mapU P heven k₁ t₁ = mapU P heven k₂ t₂) :
    k₁ = k₂ ∧ HEq t₁ t₂ := by
  have heq := Sum.inl.inj ((pfaffianIdxEquiv r s heven).injective h)
  have hk : k₁ = k₂ := (Sigma.mk.inj_iff.mp heq).1
  subst hk
  exact ⟨rfl, heq_of_eq ((isoU P k₁).injective (Subtype.ext
    (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)))⟩

private lemma mapV_injective (P : MultiBlockPathFamily D u v I J)
    {l₁ l₂ : Fin n} {t₁ t₂} (h : mapV P heven l₁ t₁ = mapV P heven l₂ t₂) :
    l₁ = l₂ ∧ HEq t₁ t₂ := by
  have heq := Sum.inr.inj ((pfaffianIdxEquiv r s heven).injective h)
  have hl : l₁ = l₂ := (Sigma.mk.inj_iff.mp heq).1
  subst hl
  exact ⟨rfl, heq_of_eq (Fin.rev_inj.mp ((isoV P l₁).injective (Subtype.ext
    (eq_of_heq (Sigma.mk.inj_iff.mp heq).2))))⟩

private lemma srcIdx_mk_cast {k : Fin m} (b : SrcIdx r) (h : b.1 = k) :
    (⟨k, h ▸ b.2⟩ : SrcIdx r) = b := by
  cases b; cases h; rfl

private lemma tgtIdx_mk_cast {l : Fin n} (d : TgtIdx s) (h : d.1 = l) :
    (⟨l, h ▸ d.2⟩ : TgtIdx s) = d := by
  cases d; cases h; rfl

private noncomputable def fiberPartnerU (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (k : Fin m)
    (t : Fin (2 * ((uUnmatched P k).card / 2))) : Fin (2 * ((uUnmatched P k).card / 2)) :=
  let a : SrcIdx r := ⟨k, (isoU P k t).1⟩
  let e := pfaffianIdxEquiv r s heven
  match e.symm (π.1 (e (.inl a))) with
  | .inl b =>
    if hblk : b.1 = k then
      if hbL : (P.endU ⟨k, hblk ▸ b.2⟩).isLeft then
        (isoU P k).symm ⟨hblk ▸ b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbL⟩⟩
      else t
    else t
  | .inr _ => t

private lemma mapU_fiberPartnerU (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (k : Fin m)
    (t : Fin (2 * ((uUnmatched P k).card / 2))) :
    mapU P heven k (fiberPartnerU P π k t) = π.1 (mapU P heven k t) := by
  let a : SrcIdx r := ⟨k, (isoU P k t).1⟩
  have hL : (P.endU a).isLeft := (Finset.mem_filter.mp (isoU P k t).2).2
  let e := pfaffianIdxEquiv r s heven
  obtain ⟨u', hu'⟩ := e.surjective (π.1 (e (.inl a)))
  rcases u' with b | c
  · have hblk : b.1 = k := ((isAdmissibleOneFactor_iff.mp π.2.1).1 a b hu'.symm).symm
    have hb_eq : (⟨k, hblk ▸ b.2⟩ : SrcIdx r) = b := srcIdx_mk_cast b hblk
    have hbL : (P.endU ⟨k, hblk ▸ b.2⟩).isLeft := by
      rcases hU : P.endU ⟨k, hblk ▸ b.2⟩ with _ | c; · rfl
      exfalso
      have huv := uvPaired_iff.mp ((π.2.2 b c).mpr (hb_eq ▸ hU))
      exact Sum.inl_ne_inr (e.injective (π.1.apply_eq_iff.mp hu'.symm |>.symm.trans huv))
    have hf : fiberPartnerU P π k t =
        (isoU P k).symm ⟨hblk ▸ b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbL⟩⟩ := by
      dsimp only [fiberPartnerU, a, e]
      rw [← hu', e.symm_apply_apply]; dsimp only
      rw [dite_eq_left hblk, dite_eq_left hbL]
    rw [hf]; dsimp only [mapU]
    rw [(isoU P k).apply_symm_apply, hb_eq, hu']
  · exfalso
    have hU := (π.2.2 a c).mp (uvPaired_iff.mpr (by simpa only [e] using hu'.symm))
    rw [hU] at hL; cases hL

private noncomputable def fiberPartnerV (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (l : Fin n)
    (t : Fin (2 * ((vUnmatched P l).card / 2))) : Fin (2 * ((vUnmatched P l).card / 2)) :=
  let c : TgtIdx s := ⟨l, (isoV P l t.rev).1⟩
  let e := pfaffianIdxEquiv r s heven
  match e.symm (π.1 (e (.inr c))) with
  | .inr d =>
    if hblk : d.1 = l then
      if hdL : (P.startV ⟨l, hblk ▸ d.2⟩).isLeft then
        ((isoV P l).symm ⟨hblk ▸ d.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdL⟩⟩).rev
      else t
    else t
  | .inl _ => t

private lemma mapV_fiberPartnerV (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (l : Fin n)
    (t : Fin (2 * ((vUnmatched P l).card / 2))) :
    mapV P heven l (fiberPartnerV P π l t) = π.1 (mapV P heven l t) := by
  let c : TgtIdx s := ⟨l, (isoV P l t.rev).1⟩
  have hL : (P.startV c).isLeft := (Finset.mem_filter.mp (isoV P l t.rev).2).2
  let e := pfaffianIdxEquiv r s heven
  obtain ⟨u', hu'⟩ := e.surjective (π.1 (e (.inr c)))
  rcases u' with a | d
  · exfalso
    have hU := (π.2.2 a c).mp (uvPaired_iff.mpr
      (by simpa only [e] using π.1.apply_eq_iff.mp hu'.symm))
    have hV := (P.match_iff a c).mp hU
    rw [hV] at hL; cases hL
  · have hblk : d.1 = l := ((isAdmissibleOneFactor_iff.mp π.2.1).2 c d hu'.symm).symm
    have hd_eq : (⟨l, hblk ▸ d.2⟩ : TgtIdx s) = d := tgtIdx_mk_cast d hblk
    have hdL : (P.startV ⟨l, hblk ▸ d.2⟩).isLeft := by
      rcases hV : P.startV ⟨l, hblk ▸ d.2⟩ with _ | a; · rfl
      exfalso
      have hU := (P.match_iff a d).mpr (hd_eq ▸ hV)
      have huv := uvPaired_iff.mp ((π.2.2 a d).mpr hU)
      have h1 : π.1 (e (.inr d)) = e (.inr c) := π.1.apply_eq_iff.mp hu'.symm
      have h2 : π.1 (e (.inr d)) = e (.inl a) :=
        π.1.apply_eq_iff.mp (by simpa only [e] using huv)
      exact Sum.inr_ne_inl (e.injective (h1.symm.trans h2))
    have hf : fiberPartnerV P π l t =
        ((isoV P l).symm ⟨hblk ▸ d.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdL⟩⟩).rev := by
      dsimp only [fiberPartnerV, c, e]
      rw [← hu', e.symm_apply_apply]; dsimp only
      rw [dite_eq_left hblk, dite_eq_left hdL]
    rw [hf]; dsimp only [mapV]
    rw [Fin.rev_rev, (isoV P l).apply_symm_apply, hd_eq, hu']

private noncomputable def fiberToUBlock (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (k : Fin m) :
    Matrix.OneFactor ((uUnmatched P k).card / 2) where
  toPerm :=
    { toFun := fiberPartnerU P π k
      invFun := fiberPartnerU P π k
      left_inv := fun t ↦ (mapU_injective P (by
        rw [mapU_fiberPartnerU, mapU_fiberPartnerU, π.1.apply_apply])).2 |> eq_of_heq
      right_inv := fun t ↦ (mapU_injective P (by
        rw [mapU_fiberPartnerU, mapU_fiberPartnerU, π.1.apply_apply])).2 |> eq_of_heq }
  mul_self := Equiv.ext fun t ↦ eq_of_heq (mapU_injective P (by
    change mapU P heven k (fiberPartnerU P π k (fiberPartnerU P π k t)) = mapU P heven k t
    rw [mapU_fiberPartnerU, mapU_fiberPartnerU, π.1.apply_apply])).2
  apply_ne' t heq := π.1.apply_ne (mapU P heven k t) (by
    rw [← mapU_fiberPartnerU P π k t]; exact congrArg (mapU P heven k) heq)

private lemma fiberToUBlock_apply (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (k : Fin m)
    (t : Fin (2 * ((uUnmatched P k).card / 2))) :
    fiberToUBlock P π k t = fiberPartnerU P π k t := rfl

private noncomputable def fiberToVBlock (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (l : Fin n) :
    Matrix.OneFactor ((vUnmatched P l).card / 2) where
  toPerm :=
    { toFun := fiberPartnerV P π l
      invFun := fiberPartnerV P π l
      left_inv := fun t ↦ (mapV_injective P (by
        rw [mapV_fiberPartnerV, mapV_fiberPartnerV, π.1.apply_apply])).2 |> eq_of_heq
      right_inv := fun t ↦ (mapV_injective P (by
        rw [mapV_fiberPartnerV, mapV_fiberPartnerV, π.1.apply_apply])).2 |> eq_of_heq }
  mul_self := Equiv.ext fun t ↦ eq_of_heq (mapV_injective P (by
    change mapV P heven l (fiberPartnerV P π l (fiberPartnerV P π l t)) = mapV P heven l t
    rw [mapV_fiberPartnerV, mapV_fiberPartnerV, π.1.apply_apply])).2
  apply_ne' t heq := π.1.apply_ne (mapV P heven l t) (by
    rw [← mapV_fiberPartnerV P π l t]; exact congrArg (mapV P heven l) heq)

private lemma fiberToVBlock_apply (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (l : Fin n)
    (t : Fin (2 * ((vUnmatched P l).card / 2))) :
    fiberToVBlock P π l t = fiberPartnerV P π l t := rfl

private noncomputable def fiberOfBlocksAux (P : MultiBlockPathFamily D u v I J)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)) :
    SrcIdx r ⊕ TgtIdx s → SrcIdx r ⊕ TgtIdx s
  | .inl a =>
    if h : (P.endU a).isLeft then
      .inl ⟨a.1, (isoU P a.1 (ρU a.1 ((isoU P a.1).symm
        ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))).1⟩
    else match P.endU a with
      | .inl _ => .inl a
      | .inr c => .inr c
  | .inr c =>
    if h : (P.startV c).isLeft then
      .inr ⟨c.1, (isoV P c.1 (ρV c.1 ((isoV P c.1).symm
        ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).rev).rev).1⟩
    else match P.startV c with
      | .inl _ => .inr c
      | .inr a => .inl a

private lemma fiberOfBlocksAux_inl_of_left (P : MultiBlockPathFamily D u v I J)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2))
    (a : SrcIdx r) (h : (P.endU a).isLeft) :
    fiberOfBlocksAux P ρU ρV (.inl a) =
      .inl ⟨a.1, (isoU P a.1 (ρU a.1 ((isoU P a.1).symm
        ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))).1⟩ :=
  dite_eq_left h

private lemma fiberOfBlocksAux_inr_of_left (P : MultiBlockPathFamily D u v I J)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2))
    (c : TgtIdx s) (h : (P.startV c).isLeft) :
    fiberOfBlocksAux P ρU ρV (.inr c) =
      .inr ⟨c.1, (isoV P c.1 (ρV c.1 ((isoV P c.1).symm
        ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).rev).rev).1⟩ :=
  dite_eq_left h

private lemma fiberOfBlocksAux_inl_of_inr (P : MultiBlockPathFamily D u v I J)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2))
    {a : SrcIdx r} {c : TgtIdx s} (h : P.endU a = .inr c) :
    fiberOfBlocksAux P ρU ρV (.inl a) = .inr c := by
  dsimp only [fiberOfBlocksAux]; rw [dite_eq_right (by simp [h]), h]

private lemma fiberOfBlocksAux_inr_of_inr (P : MultiBlockPathFamily D u v I J)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2))
    {c : TgtIdx s} {a : SrcIdx r} (h : P.startV c = .inr a) :
    fiberOfBlocksAux P ρU ρV (.inr c) = .inl a := by
  dsimp only [fiberOfBlocksAux]; rw [dite_eq_right (by simp [h]), h]

private noncomputable def blocksToFiber (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)) : CompatibleFiber P heven := by
  let e := pfaffianIdxEquiv r s heven
  have hinv : Function.Involutive (fiberOfBlocksAux P ρU ρV) := fun x ↦ by
    rcases x with a | c
    · rcases hU : P.endU a with α | c
      · have hL : (P.endU a).isLeft := by simp [hU]
        rw [fiberOfBlocksAux_inl_of_left P ρU ρV a hL]
        have hmem := Finset.mem_filter.mp (isoU P a.1 (ρU a.1 ((isoU P a.1).symm
          ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩))).2
        have hL' : (P.endU ⟨a.1, _⟩).isLeft := hmem.2
        rw [fiberOfBlocksAux_inl_of_left P ρU ρV _ hL']
        refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_))
        dsimp only
        have hsub : (⟨(isoU P a.1 (ρU a.1 ((isoU P a.1).symm
            ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩))).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩⟩ : uUnmatched P a.1) =
            isoU P a.1 (ρU a.1 ((isoU P a.1).symm
              ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩)) := Subtype.ext rfl
        rw [hsub, (isoU P a.1).symm_apply_apply, (ρU a.1).apply_apply,
          (isoU P a.1).apply_symm_apply]
      · rw [fiberOfBlocksAux_inl_of_inr P ρU ρV hU,
          fiberOfBlocksAux_inr_of_inr P ρU ρV ((P.match_iff a c).mp hU)]
    · rcases hV : P.startV c with β | a
      · have hL : (P.startV c).isLeft := by simp [hV]
        rw [fiberOfBlocksAux_inr_of_left P ρU ρV c hL]
        have hmem := Finset.mem_filter.mp (isoV P c.1 (ρV c.1 ((isoV P c.1).symm
          ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩).rev).rev).2
        have hL' : (P.startV ⟨c.1, _⟩).isLeft := hmem.2
        rw [fiberOfBlocksAux_inr_of_left P ρU ρV _ hL']
        refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
        dsimp only
        have hsub : (⟨(isoV P c.1 (ρV c.1 ((isoV P c.1).symm
            ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩).rev).rev).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩⟩ : vUnmatched P c.1) =
            isoV P c.1 (ρV c.1 ((isoV P c.1).symm
              ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩).rev).rev := Subtype.ext rfl
        rw [hsub, (isoV P c.1).symm_apply_apply, Fin.rev_rev, (ρV c.1).apply_apply,
          Fin.rev_rev, (isoV P c.1).apply_symm_apply]
      · rw [fiberOfBlocksAux_inr_of_inr P ρU ρV hV,
          fiberOfBlocksAux_inl_of_inr P ρU ρV ((P.match_iff a c).mpr hV)]
  have hne : ∀ x, fiberOfBlocksAux P ρU ρV x ≠ x := fun x heq ↦ by
    rcases x with a | c
    · rcases hU : P.endU a with α | c
      · have hL : (P.endU a).isLeft := by simp [hU]
        rw [fiberOfBlocksAux_inl_of_left P ρU ρV a hL] at heq
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).2
        have hsub : isoU P a.1 (ρU a.1 ((isoU P a.1).symm
            ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩)) =
            ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩ := Subtype.ext h2
        nth_rw 2 [← (isoU P a.1).apply_symm_apply
          ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩] at hsub
        exact (ρU a.1).apply_ne _ ((isoU P a.1).injective hsub)
      · rw [fiberOfBlocksAux_inl_of_inr P ρU ρV hU] at heq; exact Sum.inr_ne_inl heq
    · rcases hV : P.startV c with β | a
      · have hL : (P.startV c).isLeft := by simp [hV]
        rw [fiberOfBlocksAux_inr_of_left P ρU ρV c hL] at heq
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2
        have hsub : isoV P c.1 (ρV c.1 ((isoV P c.1).symm
            ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩).rev).rev =
            ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩ := Subtype.ext h2
        nth_rw 2 [← (isoV P c.1).apply_symm_apply
          ⟨c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩] at hsub
        exact (ρV c.1).apply_ne _ (Fin.rev_eq_iff.mp ((isoV P c.1).injective hsub))
      · rw [fiberOfBlocksAux_inr_of_inr P ρU ρV hV] at heq; exact Sum.inl_ne_inr heq
  let g : Fin (2 * M) → Fin (2 * M) := fun i ↦ e (fiberOfBlocksAux P ρU ρV (e.symm i))
  have hg_inv : Function.Involutive g := fun i ↦ by
    dsimp only [g]; rw [e.symm_apply_apply, hinv, e.apply_symm_apply]
  have hg_ne : ∀ i, g i ≠ i := fun i hi ↦ hne (e.symm i) (e.injective (by simpa [g] using hi))
  let π : Matrix.OneFactor M :=
    { toPerm := ⟨g, g, hg_inv, hg_inv⟩
      mul_self := Equiv.ext hg_inv
      apply_ne' := hg_ne }
  refine ⟨π, isAdmissibleOneFactor_iff.mpr ⟨fun a₁ a₂ hπ ↦ ?_, fun c₁ c₂ hπ ↦ ?_⟩, fun a c ↦ ?_⟩
  · have hf : fiberOfBlocksAux P ρU ρV (.inl a₁) = .inl a₂ := by
      simpa [π, g, e] using e.injective hπ
    rcases hU : P.endU a₁ with α | c
    · rw [fiberOfBlocksAux_inl_of_left P ρU ρV a₁ (by simp [hU])] at hf
      exact (Sigma.mk.inj_iff.mp (Sum.inl.inj hf)).1
    · rw [fiberOfBlocksAux_inl_of_inr P ρU ρV hU] at hf; cases hf
  · have hf : fiberOfBlocksAux P ρU ρV (.inr c₁) = .inr c₂ := by
      simpa [π, g, e] using e.injective hπ
    rcases hV : P.startV c₁ with β | a
    · rw [fiberOfBlocksAux_inr_of_left P ρU ρV c₁ (by simp [hV])] at hf
      exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hf)).1
    · rw [fiberOfBlocksAux_inr_of_inr P ρU ρV hV] at hf; cases hf
  · rw [uvPaired_iff]
    change e (fiberOfBlocksAux P ρU ρV (e.symm (e (.inl a)))) = e (.inr c) ↔ _
    rw [e.symm_apply_apply]
    constructor
    · intro h
      have hf := e.injective h
      rcases hU : P.endU a with α | c'
      · rw [fiberOfBlocksAux_inl_of_left P ρU ρV a (by simp [hU])] at hf; cases hf
      · rw [fiberOfBlocksAux_inl_of_inr P ρU ρV hU] at hf
        cases Sum.inr.inj hf; rfl
    · intro hU; rw [fiberOfBlocksAux_inl_of_inr P ρU ρV hU]

private lemma blocksToFiber_apply (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M)
    (ρU : ∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2))
    (ρV : ∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2))
    (x : SrcIdx r ⊕ TgtIdx s) :
    (blocksToFiber P heven ρU ρV).1 (pfaffianIdxEquiv r s heven x) =
      pfaffianIdxEquiv r s heven (fiberOfBlocksAux P ρU ρV x) := by
  dsimp only [blocksToFiber]
  change pfaffianIdxEquiv r s heven (fiberOfBlocksAux P ρU ρV
    ((pfaffianIdxEquiv r s heven).symm (pfaffianIdxEquiv r s heven x))) = _
  rw [(pfaffianIdxEquiv r s heven).symm_apply_apply]

private noncomputable def admissibleFiberEquivOneFactors (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) :
    CompatibleFiber P heven ≃
      (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)) ×
      (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)) where
  toFun π := (fiberToUBlock P π, fiberToVBlock P π)
  invFun p := blocksToFiber P heven p.1 p.2
  left_inv π := by
    apply Subtype.ext; apply Matrix.OneFactor.ext; intro i
    let e := pfaffianIdxEquiv r s heven
    obtain ⟨u₀, rfl⟩ := e.surjective i
    dsimp only [Equiv.coe_fn_mk]
    rw [blocksToFiber_apply]
    rcases u₀ with ⟨k, i₀⟩ | ⟨l, j₀⟩
    · rcases hU : P.endU ⟨k, i₀⟩ with α | c
      · have hL : (P.endU ⟨k, i₀⟩).isLeft := by simp [hU]
        let t := (isoU P k).symm ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩
        have ht : mapU P heven k t = e (.inl ⟨k, i₀⟩) := by
          dsimp only [mapU, t]; rw [(isoU P k).apply_symm_apply]
        rw [fiberOfBlocksAux_inl_of_left P _ _ ⟨k, i₀⟩ hL]
        change e (.inl ⟨k, (isoU P k (fiberPartnerU P π k t)).1⟩) = _
        rw [← ht]; exact mapU_fiberPartnerU P π k t
      · rw [fiberOfBlocksAux_inl_of_inr P _ _ hU]
        exact (uvPaired_iff.mp ((π.2.2 ⟨k, i₀⟩ c).mpr hU)).symm
    · rcases hV : P.startV ⟨l, j₀⟩ with β | a
      · have hL : (P.startV ⟨l, j₀⟩).isLeft := by simp [hV]
        let t := ((isoV P l).symm ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩).rev
        have ht : mapV P heven l t = e (.inr ⟨l, j₀⟩) := by
          dsimp only [mapV, t]; rw [Fin.rev_rev, (isoV P l).apply_symm_apply]
        rw [fiberOfBlocksAux_inr_of_left P _ _ ⟨l, j₀⟩ hL]
        change e (.inr ⟨l, (isoV P l (fiberPartnerV P π l t).rev).1⟩) = _
        rw [← ht]; exact mapV_fiberPartnerV P π l t
      · rw [fiberOfBlocksAux_inr_of_inr P _ _ hV]
        exact (π.1.apply_eq_iff.mp
          (uvPaired_iff.mp ((π.2.2 a ⟨l, j₀⟩).mpr ((P.match_iff a _).mpr hV)))).symm
  right_inv := fun ⟨ρU, ρV⟩ ↦ Prod.ext
    (funext fun k ↦ Matrix.OneFactor.ext fun t ↦ eq_of_heq (mapU_injective P (by
      dsimp only [Equiv.coe_fn_mk]
      rw [fiberToUBlock_apply, mapU_fiberPartnerU]
      dsimp only [mapU]
      rw [blocksToFiber_apply]
      have hL : (P.endU ⟨k, (isoU P k t).1⟩).isLeft := (Finset.mem_filter.mp (isoU P k t).2).2
      have hcoe : (⟨(isoU P k t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩ :
          uUnmatched P k) = isoU P k t := Subtype.ext rfl
      rw [fiberOfBlocksAux_inl_of_left P ρU ρV _ hL, hcoe, (isoU P k).symm_apply_apply])).2)
    (funext fun l ↦ Matrix.OneFactor.ext fun t ↦ eq_of_heq (mapV_injective P (by
      dsimp only [Equiv.coe_fn_mk]
      rw [fiberToVBlock_apply, mapV_fiberPartnerV]
      dsimp only [mapV]
      rw [blocksToFiber_apply]
      have hL : (P.startV ⟨l, (isoV P l t.rev).1⟩).isLeft :=
        (Finset.mem_filter.mp (isoV P l t.rev).2).2
      have hcoe : (⟨(isoV P l t.rev).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩ :
          vUnmatched P l) = isoV P l t.rev := Subtype.ext rfl
      rw [fiberOfBlocksAux_inr_of_left P ρU ρV _ hL, hcoe, (isoV P l).symm_apply_apply,
        Fin.rev_rev])).2)

private lemma admissibleFiberEquivOneFactors_apply_fst (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (π : CompatibleFiber P heven) :
    (admissibleFiberEquivOneFactors P heven π).1 = fiberToUBlock P π := rfl

private lemma admissibleFiberEquivOneFactors_apply_snd (P : MultiBlockPathFamily D u v I J)
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (π : CompatibleFiber P heven) :
    (admissibleFiberEquivOneFactors P heven π).2 = fiberToVBlock P π := rfl

private lemma fiberToUBlock_eq_of_mapU (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (k : Fin m)
    {t₁ t₂ : Fin (2 * ((uUnmatched P k).card / 2))}
    (h : π.1 (mapU P heven k t₁) = mapU P heven k t₂) :
    fiberToUBlock P π k t₁ = t₂ := by
  rw [fiberToUBlock_apply]
  exact eq_of_heq (mapU_injective P ((mapU_fiberPartnerU P π k t₁).trans h)).2

private lemma fiberToVBlock_eq_of_mapV (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) (l : Fin n)
    {t₁ t₂ : Fin (2 * ((vUnmatched P l).card / 2))}
    (h : π.1 (mapV P heven l t₁) = mapV P heven l t₂) :
    fiberToVBlock P π l t₁ = t₂ := by
  rw [fiberToVBlock_apply]
  exact eq_of_heq (mapV_injective P ((mapV_fiberPartnerV P π l t₁).trans h)).2

private lemma crossingNumber_eq_sum_blocks (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    (π : CompatibleFiber P heven) :
    Matrix.crossingNumber π.1 =
      (∑ k : Fin m, Matrix.crossingNumber (fiberToUBlock P π k)) +
      (∑ l : Fin n, Matrix.crossingNumber (fiberToVBlock P π l)) := by
  classical
  let e := pfaffianIdxEquiv r s heven
  have hcomp_cast {x x' : SrcIdx r ⊕ JIdx q} {y y' : IIdx p ⊕ TgtIdx s}
      (hx : srcBlockLt τ x x') (hy : tgtBlockLt τ y' y)
      {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk D.AdjHom s₁ t₁} {p₂ : ArrowWalk D.AdjHom s₂ t₂}
      (hdisj : AreVertexDisjoint p₁ p₂)
      (hs₁ : s₁ = srcVertex u J x) (ht₁ : t₁ = tgtVertex I v y)
      (hs₂ : s₂ = srcVertex u J x') (ht₂ : t₂ = tgtVertex I v y') : False := by
    apply (isBlockDCompatible_iff.mp hcomp) hx hy (castWalk hs₁ ht₁ p₁) (castWalk hs₂ ht₂ p₂)
    rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
  let L_U := Finset.univ.sigma fun k : Fin m ↦ (fiberToUBlock P π k).crossingArcPairs
  let L_V := Finset.univ.sigma fun l : Fin n ↦ (fiberToVBlock P π l).crossingArcPairs
  let L := Finset.disjSum L_U L_V
  have hcard_L : L.card =
      (∑ k : Fin m, Matrix.crossingNumber (fiberToUBlock P π k)) +
      (∑ l : Fin n, Matrix.crossingNumber (fiberToVBlock P π l)) := by
    rw [Finset.card_disjSum, Finset.card_sigma, Finset.card_sigma]
    simp only [Matrix.crossingNumber_def]
  rw [← hcard_L, Matrix.crossingNumber_def]
  symm
  let φ : ((Σ k : Fin m, (Fin (2 * ((uUnmatched P k).card / 2)) ×
        Fin (2 * ((uUnmatched P k).card / 2))) ×
        Fin (2 * ((uUnmatched P k).card / 2)) × Fin (2 * ((uUnmatched P k).card / 2))) ⊕
      (Σ l : Fin n, (Fin (2 * ((vUnmatched P l).card / 2)) ×
        Fin (2 * ((vUnmatched P l).card / 2))) ×
        Fin (2 * ((vUnmatched P l).card / 2)) × Fin (2 * ((vUnmatched P l).card / 2)))) →
      (Fin (2 * M) × Fin (2 * M)) × (Fin (2 * M) × Fin (2 * M))
    | .inl ⟨k, ((t₁, t₂), (t₃, t₄))⟩ =>
      ((mapU P heven k t₁, mapU P heven k t₂), (mapU P heven k t₃, mapU P heven k t₄))
    | .inr ⟨l, ((t₁, t₂), (t₃, t₄))⟩ =>
      ((mapV P heven l t₁, mapV P heven l t₂), (mapV P heven l t₃, mapV P heven l t₄))
  refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
  · rintro (⟨k, ⟨⟨t₁, t₂⟩, ⟨t₃, t₄⟩⟩⟩ | ⟨l, ⟨⟨t₁, t₂⟩, ⟨t₃, t₄⟩⟩⟩) hx
    · rcases Finset.mem_disjSum.mp hx with ⟨_, ha, heq⟩ | ⟨_, _, heq⟩
      · cases Sum.inl.inj heq
        have hx' := (Finset.mem_sigma.mp ha).2
        obtain ⟨h1, h2, h12, h23, h34⟩ := Matrix.OneFactor.mem_crossingArcPairs.mp hx'
        obtain ⟨ht12, hπ1⟩ := Matrix.OneFactor.mem_arcSet.mp h1
        obtain ⟨ht34, hπ3⟩ := Matrix.OneFactor.mem_arcSet.mp h2
        have hm := mapU_strictMono P (heven := heven) k
        refine Matrix.OneFactor.mem_crossingArcPairs.mpr ⟨Matrix.OneFactor.mem_arcSet.mpr
          ⟨hm ht12, by rw [← mapU_fiberPartnerU P π k t₁]; exact congrArg (mapU P heven k) hπ1⟩,
          Matrix.OneFactor.mem_arcSet.mpr
            ⟨hm ht34, by rw [← mapU_fiberPartnerU P π k t₃]; exact congrArg (mapU P heven k) hπ3⟩,
          hm h12, hm h23, hm h34⟩
      · cases heq
    · rcases Finset.mem_disjSum.mp hx with ⟨_, _, heq⟩ | ⟨_, hb, heq⟩
      · cases heq
      · cases Sum.inr.inj heq
        have hx' := (Finset.mem_sigma.mp hb).2
        obtain ⟨h1, h2, h12, h23, h34⟩ := Matrix.OneFactor.mem_crossingArcPairs.mp hx'
        obtain ⟨ht12, hπ1⟩ := Matrix.OneFactor.mem_arcSet.mp h1
        obtain ⟨ht34, hπ3⟩ := Matrix.OneFactor.mem_arcSet.mp h2
        have hm := mapV_strictMono P (heven := heven) l
        refine Matrix.OneFactor.mem_crossingArcPairs.mpr ⟨Matrix.OneFactor.mem_arcSet.mpr
          ⟨hm ht12, by rw [← mapV_fiberPartnerV P π l t₁]; exact congrArg (mapV P heven l) hπ1⟩,
          Matrix.OneFactor.mem_arcSet.mpr
            ⟨hm ht34, by rw [← mapV_fiberPartnerV P π l t₃]; exact congrArg (mapV P heven l) hπ3⟩,
          hm h12, hm h23, hm h34⟩
  · rintro (⟨k₁, q₁⟩ | ⟨l₁, q₁⟩) _ (⟨k₂, q₂⟩ | ⟨l₂, q₂⟩) _ heq
    · obtain ⟨hk, _⟩ := mapU_injective P (congrArg (·.1.1) heq); subst hk
      have hm := (mapU_strictMono P (heven := heven) k₁).injective
      exact congrArg Sum.inl (congrArg (Sigma.mk k₁)
        (Prod.ext (Prod.ext (hm (congrArg (·.1.1) heq)) (hm (congrArg (·.1.2) heq)))
          (Prod.ext (hm (congrArg (·.2.1) heq)) (hm (congrArg (·.2.2) heq)))))
    · exfalso; exact Sum.inl_ne_inr (e.injective (congrArg (·.1.1) heq))
    · exfalso; exact Sum.inr_ne_inl (e.injective (congrArg (·.1.1) heq))
    · obtain ⟨hl, _⟩ := mapV_injective P (congrArg (·.1.1) heq); subst hl
      have hm := (mapV_strictMono P (heven := heven) l₁).injective
      exact congrArg Sum.inr (congrArg (Sigma.mk l₁)
        (Prod.ext (Prod.ext (hm (congrArg (·.1.1) heq)) (hm (congrArg (·.1.2) heq)))
          (Prod.ext (hm (congrArg (·.2.1) heq)) (hm (congrArg (·.2.2) heq)))))
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq
    obtain ⟨hx_mem, hy_mem, hx1y1, hy1x2, hx2y2⟩ := Matrix.OneFactor.mem_crossingArcPairs.mp hq
    obtain ⟨hx12, hπx⟩ := Matrix.OneFactor.mem_arcSet.mp hx_mem
    obtain ⟨hy12, hπy⟩ := Matrix.OneFactor.mem_arcSet.mp hy_mem
    obtain ⟨ux₁, rfl⟩ := e.surjective x₁; obtain ⟨ux₂, rfl⟩ := e.surjective x₂
    obtain ⟨uy₁, rfl⟩ := e.surjective y₁; obtain ⟨uy₂, rfl⟩ := e.surjective y₂
    dsimp only at hx12 hy12 hπx hπy hx1y1 hy1x2 hx2y2
    have hrev_lt {c d : TgtIdx s} (h : e (.inr c) < e (.inr d)) :
        srcIdxEquivFin s d < srcIdxEquivFin s c := by
      rw [srcIdxEquivFin_lt_iff]
      rcases (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1.symm, h2⟩
    rcases ux₁ with a₁ | c₁ <;> rcases uy₁ with b₁ | d₁ <;>
      rcases ux₂ with a₂ | c₂ <;> rcases uy₂ with b₂ | d₂
    all_goals try exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven _ _ hx1y1).elim
    all_goals try exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven _ _ hy1x2).elim
    all_goals try exact (not_pfaffianIdxEquiv_inr_lt_inl r s heven _ _ hx2y2).elim
    · have ha : a₁.1 = a₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).1 a₁ a₂ hπx
      have hb : b₁.1 = b₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).1 b₁ b₂ hπy
      have hab : a₁.1 = b₁.1 := by
        have h1 := (pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hx1y1
        have h2 := (pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hy1x2
        have hle1 : a₁.1 ≤ b₁.1 := h1.elim le_of_lt (fun h ↦ le_of_eq h.1)
        have hle2 : b₁.1 ≤ a₁.1 :=
          h2.elim (fun h ↦ le_of_lt (ha.symm ▸ h)) (fun h ↦ le_of_eq (h.1.trans ha.symm))
        exact le_antisymm hle1 hle2
      have hU_mem (a : SrcIdx r) (ha' : a.1 = a₁.1) (b : SrcIdx r)
          (hπ : π.1 (e (.inl a)) = e (.inl b)) : (P.endU ⟨a₁.1, ha' ▸ a.2⟩).isLeft := by
        rcases hU : P.endU ⟨a₁.1, ha' ▸ a.2⟩ with _ | c; · rfl
        exfalso
        have huv := uvPaired_iff.mp ((π.2.2 a c).mpr ((srcIdx_mk_cast a ha') ▸ hU))
        exact Sum.inl_ne_inr (e.injective (hπ.symm.trans huv))
      let t₁ := (isoU P a₁.1).symm ⟨a₁.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hU_mem a₁ rfl a₂ hπx⟩⟩
      let t₂ := (isoU P a₁.1).symm ⟨ha.symm ▸ a₂.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hU_mem a₂ ha.symm a₁ (π.1.apply_eq_iff.mp hπx)⟩⟩
      let t₃ := (isoU P a₁.1).symm ⟨hab.symm ▸ b₁.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hU_mem b₁ hab.symm b₂ hπy⟩⟩
      let t₄ := (isoU P a₁.1).symm ⟨(hab.trans hb).symm ▸ b₂.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hU_mem b₂ (hab.trans hb).symm b₁ (π.1.apply_eq_iff.mp hπy)⟩⟩
      have hm := mapU_strictMono P (heven := heven) a₁.1
      have hm1 : mapU P heven a₁.1 t₁ = e (.inl a₁) := by
        dsimp only [mapU, t₁]; rw [(isoU P a₁.1).apply_symm_apply]
      have hm2 : mapU P heven a₁.1 t₂ = e (.inl a₂) := by
        dsimp only [mapU, t₂]; rw [(isoU P a₁.1).apply_symm_apply, srcIdx_mk_cast a₂ ha.symm]
      have hm3 : mapU P heven a₁.1 t₃ = e (.inl b₁) := by
        dsimp only [mapU, t₃]; rw [(isoU P a₁.1).apply_symm_apply, srcIdx_mk_cast b₁ hab.symm]
      have hm4 : mapU P heven a₁.1 t₄ = e (.inl b₂) := by
        dsimp only [mapU, t₄]
        rw [(isoU P a₁.1).apply_symm_apply, srcIdx_mk_cast b₂ (hab.trans hb).symm]
      have h12 : t₁ < t₂ := hm.lt_iff_lt.mp (by rw [hm1, hm2]; exact hx12)
      have h34 : t₃ < t₄ := hm.lt_iff_lt.mp (by rw [hm3, hm4]; exact hy12)
      have hp1 : fiberToUBlock P π a₁.1 t₁ = t₂ :=
        fiberToUBlock_eq_of_mapU P π a₁.1 (by rw [hm1, hm2]; exact hπx)
      have hp3 : fiberToUBlock P π a₁.1 t₃ = t₄ :=
        fiberToUBlock_eq_of_mapU P π a₁.1 (by rw [hm3, hm4]; exact hπy)
      have ht13 : t₁ < t₃ := hm.lt_iff_lt.mp (by rw [hm1, hm3]; exact hx1y1)
      have ht32 : t₃ < t₂ := hm.lt_iff_lt.mp (by rw [hm3, hm2]; exact hy1x2)
      have ht24 : t₂ < t₄ := hm.lt_iff_lt.mp (by rw [hm2, hm4]; exact hx2y2)
      refine ⟨.inl ⟨a₁.1, ((t₁, t₂), (t₃, t₄))⟩, Finset.inl_mem_disjSum.mpr
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Matrix.OneFactor.mem_crossingArcPairs.mpr
          ⟨Matrix.OneFactor.mem_arcSet.mpr ⟨h12, hp1⟩,
           Matrix.OneFactor.mem_arcSet.mpr ⟨h34, hp3⟩, ht13, ht32, ht24⟩⟩), ?_⟩
      simp only [φ, hm1, hm2, hm3, hm4]
    · exfalso
      have ha : a₁.1 = a₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).1 a₁ a₂ hπx
      have h_b1_blk : b₁.1 = a₁.1 := by
        have h1 := (pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hx1y1
        have h2 := (pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hy1x2
        have hle1 : a₁.1 ≤ b₁.1 := h1.elim le_of_lt (fun h ↦ le_of_eq h.1)
        have hle2 : b₁.1 ≤ a₁.1 :=
          h2.elim (fun h ↦ le_of_lt (ha.symm ▸ h)) (fun h ↦ le_of_eq (h.1.trans ha.symm))
        exact (le_antisymm hle1 hle2).symm
      have hb1_lt_a2 : srcIdxEquivFin r b₁ < srcIdxEquivFin r a₂ :=
        (srcIdxEquivFin_lt_iff r).mpr ((pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hy1x2)
      have ha1_lt_b1 : srcIdxEquivFin r a₁ < srcIdxEquivFin r b₁ :=
        (srcIdxEquivFin_lt_iff r).mpr ((pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hx1y1)
      have hU_inl (a : SrcIdx r) (a' : SrcIdx r) (hπ : π.1 (e (.inl a)) = e (.inl a')) :
          ∃ α, P.endU a = .inl α := by
        rcases hU : P.endU a with α | c; · exact ⟨α, rfl⟩
        exfalso
        exact Sum.inl_ne_inr (e.injective
          (hπ.symm.trans (uvPaired_iff.mp ((π.2.2 a c).mpr hU))))
      obtain ⟨α₁, hU1⟩ := hU_inl a₁ a₂ hπx
      obtain ⟨α₂, hU2⟩ := hU_inl a₂ a₁ (π.1.apply_eq_iff.mp hπx)
      have hUb1 : P.endU b₁ = .inr d₂ :=
        (π.2.2 b₁ d₂).mp (uvPaired_iff.mpr (by simpa only [e] using hπy))
      rcases lt_or_gt_of_ne (fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)) with hlt | hgt
      · exact hcomp_cast
          ((srcBlockLt_inl_inl τ b₁ a₂).mpr ((srcIdxEquivFin_lt_iff r).mp hb1_lt_a2))
          ((srcBlockLt_inl_inr τ ⟨a₂.1, α₂⟩ d₂).mpr (by rw [← ha, ← h_b1_blk]; exact hlt))
          (P.disjoint_walkU (fun heq ↦ hb1_lt_a2.ne (congrArg _ heq)))
          (srcVertex_inl _ _ _).symm (by rw [hUb1, tgtVertex_inr]; rfl)
          (srcVertex_inl _ _ _).symm (by rw [hU2, tgtVertex_inl]; rfl)
      · exact hcomp_cast
          ((srcBlockLt_inl_inl τ a₁ b₁).mpr ((srcIdxEquivFin_lt_iff r).mp ha1_lt_b1))
          ((srcBlockLt_inr_inl τ d₂ ⟨a₁.1, α₁⟩).mpr (by rw [← h_b1_blk]; exact hgt))
          (P.disjoint_walkU (fun heq ↦ ha1_lt_b1.ne (congrArg _ heq)))
          (srcVertex_inl _ _ _).symm (by rw [hU1, tgtVertex_inl]; rfl)
          (srcVertex_inl _ _ _).symm (by rw [hUb1, tgtVertex_inr]; rfl)
    · exfalso
      have ha : srcIdxEquivFin r a₁ < srcIdxEquivFin r b₁ :=
        (srcIdxEquivFin_lt_iff r).mpr ((pfaffianIdxEquiv_inl_lt_inl_iff r s heven).mp hx1y1)
      have hc : srcIdxEquivFin s d₂ < srcIdxEquivFin s c₂ := hrev_lt hx2y2
      have hUa1 : P.endU a₁ = .inr c₂ :=
        (π.2.2 a₁ c₂).mp (uvPaired_iff.mpr (by simpa only [e] using hπx))
      have hUb1 : P.endU b₁ = .inr d₂ :=
        (π.2.2 b₁ d₂).mp (uvPaired_iff.mpr (by simpa only [e] using hπy))
      let p₁ : ArrowWalk D.AdjHom (u a₁.1 a₁.2) (v c₂.1 c₂.2) :=
        castWalk rfl (by rw [hUa1]; rfl) (P.walkU a₁)
      let p₂ : ArrowWalk D.AdjHom (u b₁.1 b₁.2) (v d₂.1 d₂.2) :=
        castWalk rfl (by rw [hUb1]; rfl) (P.walkU b₁)
      apply hcomp.u_v ha hc p₁ p₂
      rw [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
      exact P.disjoint_walkU (fun heq ↦ ha.ne (congrArg _ heq))
    · exfalso
      have hc : d₁.1 = d₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).2 d₁ d₂ hπy
      have hc2_blk : c₂.1 = d₁.1 := by
        have h1 := (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp hy1x2
        have h2 := (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp hx2y2
        have hle1 : c₂.1 ≤ d₁.1 := h1.elim le_of_lt (fun h ↦ le_of_eq h.1.symm)
        have hle2 : d₁.1 ≤ c₂.1 :=
          h2.elim (fun h ↦ le_of_lt (hc.symm ▸ h)) (fun h ↦ le_of_eq (hc.trans h.1.symm))
        exact le_antisymm hle1 hle2
      have hd2_lt_c2 : srcIdxEquivFin s d₂ < srcIdxEquivFin s c₂ := hrev_lt hx2y2
      have hc2_lt_d1 : srcIdxEquivFin s c₂ < srcIdxEquivFin s d₁ := hrev_lt hy1x2
      have hV_inl (c : TgtIdx s) (c' : TgtIdx s) (hπ : π.1 (e (.inr c)) = e (.inr c')) :
          ∃ β, P.startV c = .inl β := by
        rcases hV : P.startV c with β | a; · exact ⟨β, rfl⟩
        exfalso; exact Sum.inr_ne_inl (e.injective (hπ.symm.trans (π.1.apply_eq_iff.mp
          (uvPaired_iff.mp ((π.2.2 a c).mpr ((P.match_iff a c).mpr hV))))))
      obtain ⟨β₁, hV1⟩ := hV_inl d₁ d₂ hπy
      obtain ⟨β₂, hV2⟩ := hV_inl d₂ d₁ (π.1.apply_eq_iff.mp hπy)
      have hVc2 : P.startV c₂ = .inr a₁ := (P.match_iff a₁ c₂).mp
        ((π.2.2 a₁ c₂).mp (uvPaired_iff.mpr (by simpa only [e] using hπx)))
      rcases lt_or_gt_of_ne (fun h ↦ Sum.inl_ne_inr (τ.pos_injective h)) with hlt | hgt
      · exact hcomp_cast
          ((srcBlockLt_inl_inr τ a₁ ⟨d₂.1, β₂⟩).mpr (by rw [← hc, ← hc2_blk]; exact hlt))
          ((srcBlockLt_inr_inr τ d₂ c₂).mpr ((srcIdxEquivFin_lt_iff s).mp hd2_lt_c2))
          (P.disjoint_walkV (fun heq ↦ hd2_lt_c2.ne (congrArg _ heq).symm))
          (by rw [hVc2, srcVertex_inl]; rfl) (tgtVertex_inr _ _ _).symm
          (by rw [hV2, srcVertex_inr]; rfl) (tgtVertex_inr _ _ _).symm
      · exact hcomp_cast
          ((srcBlockLt_inr_inl τ ⟨d₁.1, β₁⟩ a₁).mpr (by rw [← hc2_blk]; exact hgt))
          ((srcBlockLt_inr_inr τ c₂ d₁).mpr ((srcIdxEquivFin_lt_iff s).mp hc2_lt_d1))
          (P.disjoint_walkV (fun heq ↦ hc2_lt_d1.ne (congrArg _ heq).symm))
          (by rw [hV1, srcVertex_inr]; rfl) (tgtVertex_inr _ _ _).symm
          (by rw [hVc2, srcVertex_inl]; rfl) (tgtVertex_inr _ _ _).symm
    · have hc : c₁.1 = c₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).2 c₁ c₂ hπx
      have hd : d₁.1 = d₂.1 := (isAdmissibleOneFactor_iff.mp π.2.1).2 d₁ d₂ hπy
      have hcd : c₁.1 = d₁.1 := by
        have h1 := (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp hx1y1
        have h2 := (pfaffianIdxEquiv_inr_lt_inr_iff r s heven).mp hy1x2
        have hle1 : d₁.1 ≤ c₁.1 := h1.elim le_of_lt (fun h ↦ le_of_eq h.1.symm)
        have hle2 : c₁.1 ≤ d₁.1 :=
          h2.elim (fun h ↦ le_of_lt (hc ▸ h)) (fun h ↦ le_of_eq (hc.trans h.1.symm))
        exact le_antisymm hle2 hle1
      have hV_mem (c : TgtIdx s) (hc' : c.1 = c₁.1) (d : TgtIdx s)
          (hπ : π.1 (e (.inr c)) = e (.inr d)) : (P.startV ⟨c₁.1, hc' ▸ c.2⟩).isLeft := by
        rcases hV : P.startV ⟨c₁.1, hc' ▸ c.2⟩ with _ | a; · rfl
        exfalso
        have huv := uvPaired_iff.mp
          ((π.2.2 a c).mpr ((P.match_iff a c).mpr ((tgtIdx_mk_cast c hc') ▸ hV)))
        exact Sum.inr_ne_inl (e.injective (hπ.symm.trans (π.1.apply_eq_iff.mp huv)))
      let t₁ := ((isoV P c₁.1).symm ⟨c₁.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hV_mem c₁ rfl c₂ hπx⟩⟩).rev
      let t₂ := ((isoV P c₁.1).symm ⟨hc.symm ▸ c₂.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hV_mem c₂ hc.symm c₁ (π.1.apply_eq_iff.mp hπx)⟩⟩).rev
      let t₃ := ((isoV P c₁.1).symm ⟨hcd.symm ▸ d₁.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hV_mem d₁ hcd.symm d₂ hπy⟩⟩).rev
      let t₄ := ((isoV P c₁.1).symm ⟨(hcd.trans hd).symm ▸ d₂.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hV_mem d₂ (hcd.trans hd).symm d₁ (π.1.apply_eq_iff.mp hπy)⟩⟩).rev
      have hm := mapV_strictMono P (heven := heven) c₁.1
      have hm1 : mapV P heven c₁.1 t₁ = e (.inr c₁) := by
        dsimp only [mapV, t₁]; rw [Fin.rev_rev, (isoV P c₁.1).apply_symm_apply]
      have hm2 : mapV P heven c₁.1 t₂ = e (.inr c₂) := by
        dsimp only [mapV, t₂]
        rw [Fin.rev_rev, (isoV P c₁.1).apply_symm_apply, tgtIdx_mk_cast c₂ hc.symm]
      have hm3 : mapV P heven c₁.1 t₃ = e (.inr d₁) := by
        dsimp only [mapV, t₃]
        rw [Fin.rev_rev, (isoV P c₁.1).apply_symm_apply, tgtIdx_mk_cast d₁ hcd.symm]
      have hm4 : mapV P heven c₁.1 t₄ = e (.inr d₂) := by
        dsimp only [mapV, t₄]
        rw [Fin.rev_rev, (isoV P c₁.1).apply_symm_apply, tgtIdx_mk_cast d₂ (hcd.trans hd).symm]
      have h12 : t₁ < t₂ := hm.lt_iff_lt.mp (by rw [hm1, hm2]; exact hx12)
      have h34 : t₃ < t₄ := hm.lt_iff_lt.mp (by rw [hm3, hm4]; exact hy12)
      have hp1 : fiberToVBlock P π c₁.1 t₁ = t₂ :=
        fiberToVBlock_eq_of_mapV P π c₁.1 (by rw [hm1, hm2]; exact hπx)
      have hp3 : fiberToVBlock P π c₁.1 t₃ = t₄ :=
        fiberToVBlock_eq_of_mapV P π c₁.1 (by rw [hm3, hm4]; exact hπy)
      have ht13 : t₁ < t₃ := hm.lt_iff_lt.mp (by rw [hm1, hm3]; exact hx1y1)
      have ht32 : t₃ < t₂ := hm.lt_iff_lt.mp (by rw [hm3, hm2]; exact hy1x2)
      have ht24 : t₂ < t₄ := hm.lt_iff_lt.mp (by rw [hm2, hm4]; exact hx2y2)
      refine ⟨.inr ⟨c₁.1, ((t₁, t₂), (t₃, t₄))⟩, Finset.inr_mem_disjSum.mpr
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Matrix.OneFactor.mem_crossingArcPairs.mpr
          ⟨Matrix.OneFactor.mem_arcSet.mpr ⟨h12, hp1⟩,
           Matrix.OneFactor.mem_arcSet.mpr ⟨h34, hp3⟩, ht13, ht32, ht24⟩⟩), ?_⟩
      simp only [φ, hm1, hm2, hm3, hm4]

/-- Under `IsBlockDCompatible`, the sum of `oneFactorSign π` over all admissible 1-factors
compatible with a given `MultiBlockPathFamily` equals `1` (`\label{pf2}`, line 1084). -/
theorem sum_oneFactorSign_compatible_eq_one (τ : BlockOrder m n)
    (hcomp : IsBlockDCompatible D τ u v I J) (P : MultiBlockPathFamily D u v I J)
    {R : Type*} [CommRing R] {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M)
    [instF : Fintype {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π ∧
      ∀ a c, uvPaired r s heven π a c ↔ P.endU a = .inr c}] :
    (∑ π : {π : Matrix.OneFactor M // IsAdmissibleOneFactor r s heven π ∧
        ∀ a c, uvPaired r s heven π a c ↔ P.endU a = .inr c},
      (Matrix.oneFactorSign π.1 : R)) = 1 := by
  let _ : Fintype (CompatibleFiber P heven) := instF
  have hsign (π : CompatibleFiber P heven) : (Matrix.oneFactorSign π.1 : R) =
      (∏ k : Fin m,
        (Matrix.oneFactorSign ((admissibleFiberEquivOneFactors P heven π).1 k) : R)) *
      (∏ l : Fin n,
        (Matrix.oneFactorSign ((admissibleFiberEquivOneFactors P heven π).2 l) : R)) := by
    rw [admissibleFiberEquivOneFactors_apply_fst, admissibleFiberEquivOneFactors_apply_snd]
    have hu : (Matrix.oneFactorSign π.1 : ℤˣ) =
        (∏ k : Fin m, Matrix.oneFactorSign (fiberToUBlock P π k)) *
        (∏ l : Fin n, Matrix.oneFactorSign (fiberToVBlock P π l)) := by
      simp only [Matrix.oneFactorSign_def, crossingNumber_eq_sum_blocks τ hcomp P π,
        pow_add, Finset.prod_pow_eq_pow_sum]
    have hz : ((Matrix.oneFactorSign π.1 : ℤˣ) : ℤ) =
        (∏ k : Fin m, (Matrix.oneFactorSign (fiberToUBlock P π k) : ℤ)) *
        (∏ l : Fin n, (Matrix.oneFactorSign (fiberToVBlock P π l) : ℤ)) := by
      have hm := congrArg (Units.coeHom ℤ) hu
      simpa only [map_mul, map_prod, Units.coeHom_apply] using hm
    rw [hz]; push_cast; rfl
  have h1 : (∑ π : CompatibleFiber P heven, (Matrix.oneFactorSign π.1 : R)) =
      ∑ p : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)) ×
        (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)),
        (∏ k : Fin m, (Matrix.oneFactorSign (p.1 k) : R)) *
        (∏ l : Fin n, (Matrix.oneFactorSign (p.2 l) : R)) := by
    rw [Finset.sum_congr rfl fun π _ ↦ hsign π]
    exact Equiv.sum_comp (admissibleFiberEquivOneFactors P heven)
      (fun p : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)) ×
          (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)) ↦
        (∏ k : Fin m, (Matrix.oneFactorSign (p.1 k) : R)) *
        (∏ l : Fin n, (Matrix.oneFactorSign (p.2 l) : R)))
  have h2 : (∑ p : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)) ×
        (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)),
        (∏ k : Fin m, (Matrix.oneFactorSign (p.1 k) : R)) *
        (∏ l : Fin n, (Matrix.oneFactorSign (p.2 l) : R))) =
      (∑ p₁ : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)),
          ∏ k : Fin m, (Matrix.oneFactorSign (p₁ k) : R)) *
        (∑ p₂ : (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)),
          ∏ l : Fin n, (Matrix.oneFactorSign (p₂ l) : R)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hU : (∏ k : Fin m, ∑ πk : Matrix.OneFactor ((uUnmatched P k).card / 2),
        (Matrix.oneFactorSign πk : R)) =
      ∑ p₁ : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)),
        ∏ k : Fin m, (Matrix.oneFactorSign (p₁ k) : R) :=
    Fintype.prod_sum fun k (πk : Matrix.OneFactor ((uUnmatched P k).card / 2)) ↦
      (Matrix.oneFactorSign πk : R)
  have hV : (∏ l : Fin n, ∑ πl : Matrix.OneFactor ((vUnmatched P l).card / 2),
        (Matrix.oneFactorSign πl : R)) =
      ∑ p₂ : (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)),
        ∏ l : Fin n, (Matrix.oneFactorSign (p₂ l) : R) :=
    Fintype.prod_sum fun l (πl : Matrix.OneFactor ((vUnmatched P l).card / 2)) ↦
      (Matrix.oneFactorSign πl : R)
  have h3 : (∑ p₁ : (∀ k, Matrix.OneFactor ((uUnmatched P k).card / 2)),
          ∏ k : Fin m, (Matrix.oneFactorSign (p₁ k) : R)) *
        (∑ p₂ : (∀ l, Matrix.OneFactor ((vUnmatched P l).card / 2)),
          ∏ l : Fin n, (Matrix.oneFactorSign (p₂ l) : R)) = 1 := by
    rw [← hU, ← hV]
    simp_rw [sum_oneFactorSign_eq_one]
    simp
  exact h1.trans (h2.trans h3)

/-! ### 4. Main Multi-Block Pfaffian Theorem and `Fin 4` Witness -/

/-- **Main Multi-Block Pfaffian Theorem (Section 5, Theorem `\label{pf2}`, lines 1007–1095).** -/
theorem pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (τ : BlockOrder m n)
    {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
    {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
    (hcomp : IsBlockDCompatible D τ u v I J)
    (hsep : IsBlockDSeparated D u v I J)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) :
    (isAlternating_blockPfaffianMatrix hD w u v I J heven).pfaffian =
      multiBlockPathGF hD w u v I J := by
  classical
  let _ : Fintype (PairedPathFamily D u v I J heven) :=
    @Fintype.ofFinite _ (finite_pairedPathFamily hD)
  let _ : Fintype (MultiBlockPathFamily D u v I J) :=
    @Fintype.ofFinite _ (finite_multiBlockPathFamily hD u v I J)
  rw [pfaffian_blockPfaffianMatrix_eq_sum_pairedPathFamily hD w u v I J heven,
    sum_pairedPathFamily_eq_sum_isAllDisjoint hD hsep w,
    multiBlockPathGF_eq_sum]
  let Disj := {cfg : PairedPathFamily D u v I J heven // cfg.IsAllDisjoint}
  have hsub : (∑ cfg : PairedPathFamily D u v I J heven with cfg.IsAllDisjoint,
        (cfg.sign : R) * cfg.weight w) =
      ∑ cfg : Disj, (cfg.1.sign : R) * cfg.1.weight w :=
    Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp) _
  let eqv : Disj ≃ Σ P : MultiBlockPathFamily D u v I J, CompatibleFiber P heven :=
    { toFun := fun ⟨cfg, hAll⟩ ↦ ⟨cfg.toMultiBlockPathFamily hsep hAll,
        ⟨cfg.π, cfg.adm, fun a c ↦ (cfg.endU_inr_iff a c).symm.trans (by
          rw [PairedPathFamily.toMultiBlockPathFamily_endU])⟩⟩
      invFun := fun ⟨P, π⟩ ↦
        ⟨{ π := π.1, adm := π.2.1, endU := P.endU, startV := P.startV,
           endU_inr_iff := fun a c ↦ (π.2.2 a c).symm,
           startV_inr_iff := fun c a ↦ (P.match_iff a c).symm.trans (π.2.2 a c).symm,
           walkU := P.walkU, walkV := P.walkV,
           walk_match := fun a c huv ↦ P.walk_match a c ((π.2.2 a c).mp huv) },
         PairedPathFamily.isAllDisjoint_iff.mpr
           ⟨PairedPathFamily.isUDisjoint_iff.mpr P.disjoint_walkU,
            PairedPathFamily.isVDisjoint_iff.mpr P.disjoint_walkV⟩⟩
      left_inv := fun ⟨cfg, _⟩ ↦ Subtype.ext (PairedPathFamily.ext rfl
        (PairedPathFamily.toMultiBlockPathFamily_endU hsep cfg _)
        (PairedPathFamily.toMultiBlockPathFamily_startV hsep cfg _)
        (fun a ↦ PairedPathFamily.toMultiBlockPathFamily_walkU hsep cfg _ a)
        (fun c ↦ PairedPathFamily.toMultiBlockPathFamily_walkV hsep cfg _ c))
      right_inv := fun ⟨P, π⟩ ↦ by
        refine Sigma.ext (MultiBlockPathFamily.ext
          (PairedPathFamily.toMultiBlockPathFamily_endU hsep _ _)
          (PairedPathFamily.toMultiBlockPathFamily_startV hsep _ _) ?_ ?_) ?_
        · refine Function.hfunext rfl fun a₁ a₂ ha ↦ ?_
          cases eq_of_heq ha; exact PairedPathFamily.toMultiBlockPathFamily_walkU hsep _ _ a₁
        · refine Function.hfunext rfl fun c₁ c₂ hc ↦ ?_
          cases eq_of_heq hc; exact PairedPathFamily.toMultiBlockPathFamily_walkV hsep _ _ c₁
        · refine Subtype.heq_iff_coe_eq (fun π' ↦ ?_) |>.mpr rfl
          rw [PairedPathFamily.toMultiBlockPathFamily_endU] }
  rw [hsub, ← Equiv.sum_comp eqv.symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hterm (π : CompatibleFiber P heven) :
      ((eqv.symm ⟨P, π⟩).1.sign : R) * (eqv.symm ⟨P, π⟩).1.weight w =
        (Matrix.oneFactorSign π.1 : R) * P.weight w := by
    rw [sign_eq_oneFactorSign_of_isAllDisjoint τ hcomp _ (eqv.symm ⟨P, π⟩).2]
    simp only [eqv, Equiv.coe_fn_symm_mk]
    rw [PairedPathFamily.weight_def, MultiBlockPathFamily.weight_def]
  simp_rw [hterm, ← Finset.sum_mul, sum_oneFactorSign_compatible_eq_one τ hcomp P heven, one_mul]

/-- Unbundled `_root_.Matrix.pfaffian` version of
`pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF`. -/
theorem blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF [Finite V] (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (τ : BlockOrder m n)
    {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
    {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
    (hcomp : IsBlockDCompatible D τ u v I J)
    (hsep : IsBlockDSeparated D u v I J)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) :
    (blockPfaffianMatrix hD w u v I J heven).pfaffian =
      multiBlockPathGF hD w u v I J := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
    (isAlternating_blockPfaffianMatrix hD w u v I J heven)]
  exact pfaffian_blockPfaffianMatrix_eq_multiBlockPathGF hD w τ hcomp hsep heven

/-- Non-vacuous `Fin 4` (`m = 2, n = 2`) instantiation of `\label{pf2}` using
`exists_multiBlock_fin_four_witness`: both sides are strictly positive integers and equal. -/
theorem multiBlockPathGF_fin_four_witness :
    ∃ (D : _root_.Digraph (Fin 4)) (hD : D.IsAcyclic) (w : ∀ x y, D.AdjHom x y → ℤ)
      (τ : BlockOrder 2 2) (u v : ∀ _ : Fin 2, Fin 1 → Fin 4) (I J : ∀ _ : Fin 2, Fin 0 → Fin 4)
      (heven : ∑ _ : Fin 2, 1 + ∑ _ : Fin 2, 1 = 2 * 2),
      IsBlockDCompatible D τ u v I J ∧ IsBlockDSeparated D u v I J ∧
      0 < multiBlockPathGF hD w u v I J ∧
      (blockPfaffianMatrix hD w u v I J heven).pfaffian = multiBlockPathGF hD w u v I J := by
  classical
  obtain ⟨D, hD, w, τ, u, v, I, J, heven, P₀, _, hw, hcomp, hsep, hP₀, _⟩ :=
    exists_multiBlock_fin_four_witness
  let _ : Fintype (MultiBlockPathFamily D u v I J) :=
    @Fintype.ofFinite _ (finite_multiBlockPathFamily hD u v I J)
  have hgf_pos : 0 < multiBlockPathGF hD w u v I J := by
    rw [multiBlockPathGF_eq_sum]
    refine Finset.sum_pos' (fun P _ ↦ ?_) ⟨P₀, Finset.mem_univ _, hP₀⟩
    rw [MultiBlockPathFamily.weight_def]
    refine mul_nonneg (Finset.prod_nonneg fun a _ ↦ ?_) (Finset.prod_nonneg fun c _ ↦ ?_)
    · rw [pathWeight_def]
      exact List.prod_nonneg fun _ hz ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact le_of_lt (hw _ _ _)
    · split_ifs
      · rw [pathWeight_def]
        exact List.prod_nonneg fun _ hz ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact le_of_lt (hw _ _ _)
      · exact zero_le_one
  exact ⟨D, hD, w, τ, u, v, I, J, heven, hcomp, hsep, hgf_pos,
    blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF hD w τ hcomp hsep heven⟩

end MultiBlockPfaffian

end PathPfaffians
end Papers.arxiv_2404_00281
