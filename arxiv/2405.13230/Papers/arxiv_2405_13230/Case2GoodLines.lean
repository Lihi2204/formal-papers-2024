module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2Matching

/-!
# Case 2 Good-Line Classification Setup and Inclusion Theorem

Defines the good-line filter `goodPairsList` and `goodLinesSet m1 m2 t2` for Case 2 of Crnković,
De Boeck, Pavese, and Švob (`arXiv:2405.13230`, `main.tex`, lines 681–684), and proves that every
line `e ∈ E \ (L0 ∪ L1 ∪ L2)` of a $(6, 2, 1, 0; 2)$ $q$-Deza graph in standard position lies in
`goodLinesSet m1 m2 t2`, while `goodLinesSet m1 m2 t2` is disjoint from `L0 ∪ L1 ∪ L2`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section GoodLinesSetup

/-- The $10$ candidate points in $H_0 \setminus (\Sigma_0 \cup \mathcal{Q}_0)$. -/
@[expose] def h0Cands : List (Fin 64) := [5, 6, 11, 15, 20, 23, 25, 26, 29, 30]

/-- Matching points `q₀` along the unique $E_{H_0}$-line through each point of `h0Cands`. -/
@[expose] def h0Other : List (Fin 64) := [2, 2, 22, 21, 8, 12, 16, 21, 11, 19]

/-- The $16$ points of $H_1 \setminus \Sigma_0$. -/
@[expose] def h1MinusSigBits : List (Fin 64) :=
  [32, 35, 36, 39, 41, 42, 45, 46, 49, 50, 53, 54, 56, 59, 60, 63]

/-- The $16$ points of $H_2 \setminus \Sigma_0$. -/
@[expose] def h2MinusSigBits : List (Fin 64) :=
  [33, 34, 37, 38, 40, 43, 44, 47, 48, 51, 52, 55, 57, 58, 61, 62]

/-- The $15$ nonzero points of $\Sigma_0$. -/
@[expose] def sig0Bits : List (Fin 64) :=
  [3, 4, 7, 9, 10, 13, 14, 17, 18, 21, 22, 24, 27, 28, 31]

/-- Build a 64-bit membership bitmask from a list of `Fin 64` points. -/
@[expose] def maskOfList (l : List (Fin 64)) : UInt64 :=
  l.foldl (fun acc k ↦ acc ||| ((1 : UInt64) <<< k.1.toUInt64)) 0

/-- Test whether bit `k` is set in a 64-bit `UInt64` bitmask. -/
@[expose] def inMask (mask : UInt64) (k : Fin 64) : Bool :=
  ((mask >>> k.1.toUInt64) &&& 1) == 1

/-- Bad-point bitmask for $\mathcal{X} = \Sigma_0 \cup \mathcal{Q}_0 \cup \mathcal{Q}_1 \cup
\mathcal{Q}_2$. -/
@[expose] def badXMask (m1 m2 : Fin 96) (t2 : Fin 16) : UInt64 :=
  let q0 := badexQBits.map fun k ↦ (⟨k.1, by omega⟩ : Fin 64)
  let q1 := mappedQ m1 0 phi1BitMat
  let q2 := mappedQ m2 t2 phi2BitMat
  maskOfList (sig0Bits ++ q0 ++ q1 ++ q2)

/-- List of all good line pairs `(p₀, p₁)` for a triple `(m1, m2, t2)`. -/
@[expose] def goodPairsList (m1 m2 : Fin 96) (t2 : Fin 16) : List (Fin 64 × Fin 64) :=
  let mask := badXMask m1 m2 t2
  let pairs1 := mappedPairs m1 0 phi1BitMat
  let pairs2 := mappedPairs m2 t2 phi2BitMat
  let p1Data := h1MinusSigBits.map fun p1 ↦ (p1, lineOtherBit6 pairs1 p1)
  (h0Cands.zip h0Other).flatMap fun (p0, q0) ↦
    p1Data.filterMap fun (p1, q1) ↦
      if inMask mask p1 then none
      else
        let p2 := bitAdd6 p0 p1
        if inMask mask p2 then none
        else
          let t0a := bitAdd6 q0 p1
          let t0b := bitAdd6 q0 p2
          let t1a := bitAdd6 q1 p0
          let t1b := bitAdd6 q1 p2
          if inMask mask t0a || inMask mask t0b || inMask mask t1a || inMask mask t1b then none
          else
            let q2 := lineOtherBit6 pairs2 p2
            let t2a := bitAdd6 q2 p0
            let t2b := bitAdd6 q2 p1
            if inMask mask t2a || inMask mask t2b then none else some (p0, p1)

/-- Set of good lines in $\mathrm{PG}(5, 2)$ for a triple `(m1, m2, t2)`. -/
def goodLinesSet (m1 m2 : Fin 96) (t2 : Fin 16) : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  (fun pr : Fin 64 × Fin 64 ↦ line6OfBits pr.1 pr.2) '' {pr | pr ∈ goodPairsList m1 m2 t2}

lemma goodLinesSet_def (m1 m2 : Fin 96) (t2 : Fin 16) :
    goodLinesSet m1 m2 t2 =
      (fun pr : Fin 64 × Fin 64 ↦ line6OfBits pr.1 pr.2) ''
        {pr | pr ∈ goodPairsList m1 m2 t2} := by
  unfold goodLinesSet; rfl

lemma bitInLine6_eq (k : Fin 64) (p : Fin 64 × Fin 64) :
    bitInLine6 k p = (k == p.1 || k == p.2 || k == bitAdd6 p.1 p.2) := rfl

end GoodLinesSetup

section GoodLineInclusion

/-- Push a vector-pair of `mappedPairs` into `mappedBadexLines`. -/
lemma mappedPairs_subset_mappedBadexLines {m : Fin 96} {t : Fin 16}
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {phi : BitMat56}
    (hφ : ∀ v, vec6Equiv (φ v) = phi.vecMul (vec5Equiv v))
    {pr : Fin 64 × Fin 64} (hpr : pr ∈ mappedPairs m t phi) :
    line6OfBits pr.1 pr.2 ∈ mappedBadexLines m t φ := by
  change pr ∈ badex5Pairs.map _ at hpr
  rw [List.mem_map] at hpr
  obtain ⟨q, hq, rfl⟩ := hpr
  have he5 : line5OfBits q.1 q.2 ∈ badexLines := by
    rw [badexLines_eq_badex5Pairs]; exact ⟨q, hq, rfl⟩
  have hmap : (k : Fin 32) →
      φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k))) := fun k ↦ by
    apply vec6Equiv.injective
    rw [hφ, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m), vec5Equiv.apply_symm_apply,
      vec6Equiv.apply_symm_apply]
  rw [mappedBadexLines_def]
  refine ⟨(line5OfBits q.1 q.2).map (rowEquiv (m96GL m * t16GL t)).toLinearMap,
    ⟨_, he5, rfl⟩, ?_⟩
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton]
  change Submodule.span (ZMod 2)
      {φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm q.1)),
       φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm q.2))} = _
  rw [hmap q.1, hmap q.2]

private lemma line6OfBits_eq_sup_of_mem {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : Module.finrank (ZMod 2) e = 2) {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hae : vec6Equiv.symm a ∈ e) (hbe : vec6Equiv.symm b ∈ e) :
    line6OfBits a b = e := by
  have : FiniteDimensional (ZMod 2) e := Module.finite_of_finrank_pos (by omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [line6OfBits_def, Submodule.span_le]
    rintro v (rfl | rfl) <;> assumption
  · rw [finrank_line6OfBits ha hb hab, he]

/-- Cardinality of `mappedBadexLines m t φ` for an injective linear map `φ`. -/
lemma ncard_mappedBadexLines (m : Fin 96) (t : Fin 16)
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} (hφ : Function.Injective φ) :
    (mappedBadexLines m t φ).ncard = 15 := by
  rw [mappedBadexLines_def,
    Set.ncard_image_of_injective _ (Submodule.map_injective_of_injective hφ),
    Set.ncard_image_of_injective _
      (Submodule.map_injective_of_injective (rowEquiv (m96GL m * t16GL t)).injective),
    ncard_badexLines]

private lemma mem_badexQ_of_bit {q : Fin 32} (hq : q ∈ badexQBits) :
    lineVertex (ZMod 2) (symm_bit5_ne_zero (by
      have hdec : badexQBits.all (fun x ↦ x != 0) = true := by decide
      exact bne_iff_ne.mp (List.all_eq_true.mp hdec q hq))) ∈ badexQ := by
  change q ∈ ([1, 2, 4, 8, 16, 19, 12] : List (Fin 32)) at hq
  rw [mem_badexQ_iff]
  rcases List.mem_cons.mp hq with rfl | hq
  · left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP1,
      symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 0] = 1)]
  rcases List.mem_cons.mp hq with rfl | hq
  · right; left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP2,
      symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 0, 0] = 2)]
  rcases List.mem_cons.mp hq with rfl | hq
  · right; right; left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP3,
      symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
  rcases List.mem_cons.mp hq with rfl | hq
  · right; right; right; left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP4,
      symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8)]
  rcases List.mem_cons.mp hq with rfl | hq
  · right; right; right; right; left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP5,
      symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 0, 1] = 16)]
  rcases List.mem_cons.mp hq with rfl | hq
  · right; right; right; right; right; left; apply Subtype.ext; rw [coe_lineVertex, coe_badexP6,
      symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 1] = 19)]
  · rw [List.mem_singleton] at hq; subst hq
    right; right; right; right; right; right; apply Subtype.ext; rw [coe_lineVertex, coe_badexP7,
      symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 1, 0] = 12)]

private lemma mem_hyperplaneSpecialPts_of_mappedQ {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hH : Module.finrank (ZMod 2) H = 5)
    {m : Fin 96} {t : Fin 16} {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)}
    (hφ_inj : Function.Injective φ) {phi : BitMat56}
    (hφ : ∀ v, vec6Equiv (φ v) = phi.vecMul (vec5Equiv v))
    (hH_eq : hyperplaneLines E H = mappedBadexLines m t φ)
    {k : Fin 64} (hk_mem : k ∈ mappedQ m t phi) (hk_nz : k ≠ 0) :
    lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz) ∈ hyperplaneSpecialPts hE.isRegular H := by
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  change k ∈ badexQBits.map _ at hk_mem
  rw [List.mem_map] at hk_mem
  obtain ⟨q, hq_mem, hqk⟩ := hk_mem
  have hq_nz : q ≠ 0 := by
    have hdec : badexQBits.all (fun x ↦ x != 0) = true := by decide
    exact bne_iff_ne.mp (List.all_eq_true.mp hdec q hq_mem)
  let Q := lineVertex (ZMod 2) (symm_bit5_ne_zero hq_nz)
  have hQ_mem : Q ∈ badexQ := mem_badexQ_of_bit hq_mem
  obtain ⟨h3, -⟩ := ncard_badexLines_through_eq_three_of_mem_badexQ hQ_mem
  let f := φ.comp (rowEquiv (m96GL m * t16GL t)).toLinearMap
  have hf_inj : Function.Injective f := hφ_inj.comp (rowEquiv (m96GL m * t16GL t)).injective
  have hf_img : f (vec5Equiv.symm q) = vec6Equiv.symm k := by
    apply vec6Equiv.injective
    rw [← hqk, LinearMap.comp_apply, hφ, LinearEquiv.coe_coe, rowEquiv_mul,
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m),
      vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
  let P := lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz)
  have hP_le_H : P.1 ≤ H := by
    have hpos : 0 < ({e ∈ badexLines | Q.1 ≤ e}).ncard := by rw [h3]; decide
    obtain ⟨S, hS⟩ := (Set.ncard_pos (s := {e ∈ badexLines | Q.1 ≤ e})).mp hpos
    have hfS_mem : S.map f ∈ mappedBadexLines m t φ := by
      rw [mappedBadexLines_def]
      exact ⟨S.map (rowEquiv (m96GL m * t16GL t)).toLinearMap,
        ⟨S, hS.1, rfl⟩, (Submodule.map_comp _ _ _).symm⟩
    rw [← hH_eq, mem_hyperplaneLines_iff] at hfS_mem
    have hPf : P.1 ≤ S.map f := by
      rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hf_img]
      exact Submodule.mem_map_of_mem
        (hS.2 (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self _))
    exact hPf.trans hfS_mem.2
  have hset_eq : (Submodule.map f) '' {e ∈ badexLines | Q.1 ≤ e} =
      {e ∈ hyperplaneLines E H | P.1 ≤ e} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, hH_eq, mappedBadexLines_def]
    constructor
    · rintro ⟨e₀, ⟨he₀, hQe⟩, rfl⟩
      refine ⟨⟨e₀.map (rowEquiv (m96GL m * t16GL t)).toLinearMap,
        ⟨e₀, he₀, rfl⟩, (Submodule.map_comp _ _ _).symm⟩, ?_⟩
      rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hf_img]
      exact Submodule.mem_map_of_mem
        (hQe (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self _))
    · rintro ⟨⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩, hPe⟩
      refine ⟨e₀, ⟨he₀, ?_⟩, Submodule.map_comp _ _ _⟩
      rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hm : f (vec5Equiv.symm q) ∈ e₀.map f := by
        rw [hf_img, Submodule.map_comp]
        exact hPe (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self _)
      obtain ⟨w, hw, hwe⟩ := hm
      exact (hf_inj hwe) ▸ hw
  have hnc3 : ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard = 3 := by
    rw [← hset_eq, Set.ncard_image_of_injective _ (Submodule.map_injective_of_injective hf_inj), h3]
  exact (ncard_hyperplaneLines_through_eq_three_iff h6 hE hH hP_le_H).mp hnc3

private lemma fin64_toUInt64_toNat (j : Fin 64) : j.1.toUInt64.toNat = j.1 := by
  revert j; decide

private lemma inMask_iff_testBit (m : UInt64) (j : Fin 64) :
    inMask m j = true ↔ m.toNat.testBit j.1 = true := by
  have hj1 := fin64_toUInt64_toNat j
  have hj2 : j.1 % 64 = j.1 := Nat.mod_eq_of_lt j.2
  simp only [inMask, beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg UInt64.toNat h
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj1, hj2, UInt64.toNat_ofNat] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at *
    simpa using h1
  · intro h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj1, hj2, UInt64.toNat_ofNat]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    simpa using h

private lemma mem_list_of_inMask (l : List (Fin 64)) (k : Fin 64)
    (hk : inMask (maskOfList l) k = true) : k ∈ l := by
  have hk' := (inMask_iff_testBit (maskOfList l) k).mp hk
  have hgen : ∀ (acc : UInt64) (xs : List (Fin 64)),
      (xs.foldl (fun a x ↦ a ||| ((1 : UInt64) <<< x.1.toUInt64)) acc).toNat.testBit k.1 = true →
      acc.toNat.testBit k.1 = true ∨ k ∈ xs := by
    intro acc xs hxs
    induction xs generalizing acc with
    | nil => exact Or.inl hxs
    | cons x tl ih =>
      rw [List.foldl_cons] at hxs
      rcases ih _ hxs with hacc | htl
      · have hor : acc.toNat.testBit k.1 = true ∨ k = x := by
          simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_one,
            Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with ha | hbit
          · exact Or.inl ha
          · right
            have hx_eq := fin64_toUInt64_toNat x
            have hx_mod64 : x.1 % 64 = x.1 := Nat.mod_eq_of_lt x.2
            rw [hx_eq, hx_mod64] at hbit
            have hpow_lt : 1 <<< x.1 < 2 ^ 64 := by
              rw [Nat.shiftLeft_eq, one_mul]
              exact Nat.pow_lt_pow_right (by decide) x.2
            rw [Nat.mod_eq_of_lt hpow_lt, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
              decide_eq_true_eq] at hbit
            exact Fin.ext hbit.symm
        rcases hor with ha | rfl
        · exact Or.inl ha
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ htl)
  rcases hgen 0 l hk' with h0 | hmem
  · exfalso; simp at h0
  · exact hmem

private lemma inMask_of_mem_list (l : List (Fin 64)) (k : Fin 64) (hk : k ∈ l) :
    inMask (maskOfList l) k = true := by
  rw [inMask_iff_testBit]
  have hgen : ∀ (acc : UInt64) (xs : List (Fin 64)),
      (acc.toNat.testBit k.1 = true ∨ k ∈ xs) →
      (xs.foldl (fun a x ↦ a ||| ((1 : UInt64) <<< x.1.toUInt64)) acc).toNat.testBit k.1 =
        true := by
    intro acc xs h
    induction xs generalizing acc with
    | nil =>
      rcases h with h0 | hmem
      · exact h0
      · simp at hmem
    | cons x tl ih =>
      rw [List.foldl_cons]
      apply ih
      rcases h with h0 | hmem
      · left
        rw [UInt64.toNat_or, Nat.testBit_or, h0, Bool.true_or]
      · rcases List.mem_cons.mp hmem with rfl | htl
        · left
          rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, UInt64.toNat_one]
          have hk_eq := fin64_toUInt64_toNat k
          have hk_mod64 : k.1 % 64 = k.1 := Nat.mod_eq_of_lt k.2
          rw [hk_eq, hk_mod64]
          have hpow_lt : 1 <<< k.1 < 2 ^ 64 := by
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) k.2
          rw [Nat.mod_eq_of_lt hpow_lt, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            decide_eq_true rfl, Bool.or_true]
        · right; exact htl
  exact hgen 0 l (Or.inr hk)

private lemma inMask_badXMask_contradiction {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub)
    {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (heE : e ∈ E)
    (hn0 : ¬ e ≤ h0Sub) (hn1 : ¬ e ≤ h1Sub) (hn2 : ¬ e ≤ h2Sub)
    {k : Fin 64} (hk_nz : k ≠ 0) (hke : vec6Equiv.symm k ∈ e) :
    inMask (badXMask m1 m2 t2) k = false := by
  by_contra htrue
  have hmem_list : k ∈ sig0Bits ++ (badexQBits.map fun x ↦ (⟨x.1, by omega⟩ : Fin 64)) ++
      mappedQ m1 0 phi1BitMat ++ mappedQ m2 t2 phi2BitMat := by
    have htr : inMask (badXMask m1 m2 t2) k = true := Bool.eq_true_of_not_eq_false htrue
    simpa [badXMask, List.append_assoc] using mem_list_of_inMask _ k htr
  have hnot_sig : vec6Equiv.symm k ∉ sigma0Sub := by
    intro hsig
    have he2 : Module.finrank (ZMod 2) e = 2 := hE.isSubspaceGraph.finrank_eq heE
    have hcard3 : ({P : Vertex (ZMod 2) (Fin 6 → ZMod 2) | P.1 ≤ e}).ncard = 3 := by
      have := ncard_vertex_le e
      rw [he2, ZMod.card, qBinom_two_one_nat] at this; exact this
    have hex_ne : ∃ w ∈ e, w ≠ 0 ∧ w ≠ vec6Equiv.symm k := by
      let P0 := lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz)
      have hne_pt : ∃ P1 ∈ {P : Vertex (ZMod 2) (Fin 6 → ZMod 2) | P.1 ≤ e}, P1 ≠ P0 := by
        by_contra hall
        push Not at hall
        have hsub : {P : Vertex (ZMod 2) (Fin 6 → ZMod 2) | P.1 ≤ e} ⊆ {P0} :=
          fun P hP ↦ Set.mem_singleton_iff.mpr (hall P hP)
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_singleton, hcard3] at hle; omega
      obtain ⟨P1, hP1e, hP1ne⟩ := hne_pt
      obtain ⟨w, hw_nz, hw_span⟩ := exists_span_singleton_eq P1
      refine ⟨w, hP1e (hw_span ▸ Submodule.mem_span_singleton_self w), hw_nz, fun hwk ↦ ?_⟩
      apply hP1ne
      apply Subtype.ext
      rw [← hw_span, hwk, coe_lineVertex]
    obtain ⟨w, hwe, hw_nz, hwk⟩ := hex_ne
    have hsp : e = Submodule.span (ZMod 2) {vec6Equiv.symm k, w} := by
      have : FiniteDimensional (ZMod 2) e := Module.finite_of_finrank_pos (by omega)
      have hne_v : lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz) ≠ lineVertex (ZMod 2) hw_nz :=
        fun h ↦ hwk.symm ((lineVertex_eq_iff_zmod_two (symm_bit6_ne_zero hk_nz) hw_nz).mp h)
      apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
      · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
      · rw [← span_pair_eq_sup_zmod_two (symm_bit6_ne_zero hk_nz) hw_nz,
          finrank_sup_vertex hne_v, he2]
    rcases mem_h0_or_h1_or_h2 w with hw0 | hw1 | hw2
    · apply hn0
      rw [hsp, Submodule.span_le]
      rintro x (rfl | rfl)
      exacts [(sigma0Sub_def ▸ hsig).1, hw0]
    · apply hn1
      rw [hsp, Submodule.span_le]
      rintro x (rfl | rfl)
      exacts [(sigma0Sub_def ▸ hsig).2, hw1]
    · apply hn2
      rw [hsp, Submodule.span_le]
      rintro x (rfl | rfl)
      exacts [(h0Sub_inf_h2Sub ▸ hsig).2, hw2]
  have hP_le : (lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz)).1 ≤ e := by
    rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hke
  simp only [List.mem_append] at hmem_list
  rcases hmem_list with ((hsig_m | hq0_m) | hq1_m) | hq2_m
  · apply hnot_sig
    have hdec : sig0Bits.all (fun x ↦ dotZeroBit6 32 x && dotZeroBit6 27 x) = true := by decide
    have h := List.all_eq_true.mp hdec k hsig_m
    simp only [Bool.and_eq_true] at h
    rw [sigma0Sub_def, Submodule.mem_inf, h0Sub_def, h1Sub_def, mem_hyperplane6OfNormal_iff,
      mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff, ← dotZeroBit6_eq_true_iff]
    simpa [vec6Equiv.apply_symm_apply] using h
  · rw [List.mem_map] at hq0_m
    obtain ⟨q, hq_m, hqk⟩ := hq0_m
    have hq_nz : q ≠ 0 := by
      have hdec : badexQBits.all (fun x ↦ x != 0) = true := by decide
      exact bne_iff_ne.mp (List.all_eq_true.mp hdec q hq_m)
    have hP_q : lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz) =
        liftVertex5 (lineVertex (ZMod 2) (symm_bit5_ne_zero hq_nz)) := by
      apply Subtype.ext
      rw [coe_liftVertex5, coe_lineVertex, coe_lineVertex, Submodule.map_span,
        Set.image_singleton, embed5to6_vec5Equiv_symm]
      have hqk' : (⟨q.1, by omega⟩ : Fin 64) = k := hqk
      rw [hqk']
    have hP_sp : lineVertex (ZMod 2) (symm_bit6_ne_zero hk_nz) ∈
        hyperplaneSpecialPts hE.isRegular h0Sub := by
      rw [hyperplaneSpecialPts_h0Sub_eq_badex6Q hE hH0, hP_q, badex6Q_def]
      exact ⟨_, mem_badexQ_of_bit hq_m, rfl⟩
    exact hn0 ((le_nhdSubspace_of_mem_of_le hE.isRegular heE hP_le).trans
      (mem_hyperplaneSpecialPts_iff.mp hP_sp))
  · have hP_sp := mem_hyperplaneSpecialPts_of_mappedQ hE finrank_h1Sub phi1Sub_injective
      vec6Equiv_phi1Sub hH1 hq1_m hk_nz
    exact hn1 ((le_nhdSubspace_of_mem_of_le hE.isRegular heE hP_le).trans
      (mem_hyperplaneSpecialPts_iff.mp hP_sp))
  · have hP_sp := mem_hyperplaneSpecialPts_of_mappedQ hE finrank_h2Sub phi2Sub_injective
      vec6Equiv_phi2Sub hH2 hq2_m hk_nz
    exact hn2 ((le_nhdSubspace_of_mem_of_le hE.isRegular heE hP_le).trans
      (mem_hyperplaneSpecialPts_iff.mp hP_sp))

private lemma third_line_mem_of_two {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hreg : IsRegular E 2) {e₁ e₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) {p a b : Fin 64} (hp : p ≠ 0) (hab : a ≠ b)
    (hpt : p ≠ bitAdd6 a b)
    (hpe₁ : vec6Equiv.symm p ∈ e₁) (hae₁ : vec6Equiv.symm a ∈ e₁)
    (hpe₂ : vec6Equiv.symm p ∈ e₂) (hbe₂ : vec6Equiv.symm b ∈ e₂) :
    line6OfBits p (bitAdd6 a b) ∈ E := by
  have ht_nz : bitAdd6 a b ≠ 0 := fun h ↦ hab (by
    have h1 := congrArg (fun x ↦ bitAdd6 a x) h
    have hxor : ∀ x y : Fin 64, bitAdd6 x (bitAdd6 x y) = y := fun x y ↦ Fin.ext (by
      simp only [bitAdd6_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
    have hz0 : ∀ x : Fin 64, bitAdd6 x 0 = x := fun x ↦ Fin.ext (by simp)
    rw [hxor, hz0] at h1; exact h1.symm)
  let P := lineVertex (ZMod 2) (symm_bit6_ne_zero hp)
  have hP₁ : P.1 ≤ e₁ := by
    rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hpe₁
  have hP₂ : P.1 ≤ e₂ := by
    rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hpe₂
  have ha_nhd := le_nhdSubspace_of_mem_of_le hreg he₁ hP₁ hae₁
  have hb_nhd := le_nhdSubspace_of_mem_of_le hreg he₂ hP₂ hbe₂
  have hle_nhd : line6OfBits p (bitAdd6 a b) ≤ hreg.nhdSubspace P := by
    rw [line6OfBits_def, Submodule.span_le]
    rintro v (rfl | rfl)
    · exact (lineVertex_le_iff_mem (symm_bit6_ne_zero hp)).mp (hreg.le_nhdSubspace_self P)
    · have hadd : vec6Equiv.symm (bitAdd6 a b) = vec6Equiv.symm a + vec6Equiv.symm b :=
        vec6Equiv.injective (by simp [vec6Equiv_add])
      rw [hadd]
      exact (hreg.nhdSubspace P).add_mem ha_nhd hb_nhd
  have hP_line : P.1 ≤ line6OfBits p (bitAdd6 a b) := by
    rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, line6OfBits_def]
    exact Submodule.subset_span (Set.mem_insert _ _)
  exact (hreg.mem_iff_le_nhdSubspace (finrank_line6OfBits hp ht_nz hpt) hP_line).mpr hle_nhd

private lemma finrank_inter_hyperplane_eq_one {e H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : Module.finrank (ZMod 2) e = 2) (hH : Module.finrank (ZMod 2) H = 5)
    (hne : ¬ e ≤ H) : Module.finrank (ZMod 2) ↥(e ⊓ H) = 1 := by
  have htop : e ⊔ H = ⊤ := by
    have hlt : H < e ⊔ H := lt_of_le_of_ne le_sup_right fun h ↦ hne (h ▸ le_sup_left)
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := Submodule.finrank_le (e ⊔ H)
    rw [Module.finrank_fin_fun] at hle
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq e H
  rw [htop, finrank_top, Module.finrank_fin_fun, he, hH] at hsum
  omega

private lemma exists_nonzero_mem_inter {e H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : Module.finrank (ZMod 2) e = 2) (hH : Module.finrank (ZMod 2) H = 5)
    (hne : ¬ e ≤ H) : ∃ k : Fin 64, k ≠ 0 ∧ vec6Equiv.symm k ∈ e ∧ vec6Equiv.symm k ∈ H := by
  have h1 := finrank_inter_hyperplane_eq_one he hH hne
  have hpos : 0 < Module.finrank (ZMod 2) ↥(e ⊓ H) := by omega
  have hnt : Nontrivial ↥(e ⊓ H) := Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : ↥(e ⊓ H))
  have hv_nz : (v : Fin 6 → ZMod 2) ≠ 0 := fun hz ↦ hv (Subtype.ext hz)
  refine ⟨vec6Equiv (v : Fin 6 → ZMod 2),
    fun hz ↦ hv_nz ((vec6Equiv_eq_zero_iff (v : Fin 6 → ZMod 2)).mp hz), ?_⟩
  rw [vec6Equiv.symm_apply_apply]
  exact v.2

private def badexQBits64 : List (Fin 64) :=
  badexQBits.map fun x ↦ (⟨x.1, by omega⟩ : Fin 64)

private lemma check_sig0Bits_complete :
    (List.finRange 64).all (fun k ↦
      !(k != 0 && dotZeroBit6 32 k && dotZeroBit6 27 k) || k ∈ sig0Bits) = true := by decide

private lemma check_h0Cands_complete :
    (List.finRange 64).all (fun k ↦
      !(k != 0 && dotZeroBit6 32 k && !dotZeroBit6 27 k && !(k ∈ badexQBits64)) ||
        k ∈ h0Cands) = true := by decide

private lemma check_h1MinusSigBits_complete :
    (List.finRange 64).all (fun k ↦
      !(dotZeroBit6 27 k && !dotZeroBit6 32 k) || k ∈ h1MinusSigBits) = true := by decide

private lemma check_h2MinusSigBits_complete :
    (List.finRange 64).all (fun k ↦
      !(dotZeroBit6 59 k && !dotZeroBit6 32 k) || k ∈ h2MinusSigBits) = true := by decide

private lemma check_h0_zip_pair :
    (h0Cands.zip h0Other).all (fun pr ↦
      badex6Pairs.any (fun e ↦
        (pr.1 == e.1 || pr.1 == e.2 || pr.1 == bitAdd6 e.1 e.2) &&
        (pr.2 == e.1 || pr.2 == e.2 || pr.2 == bitAdd6 e.1 e.2)) &&
      pr.2 != pr.1 && pr.2 != 0) = true := by decide

private lemma check_h0Cands_mem_zip :
    h0Cands.all (fun p0 ↦ (h0Cands.zip h0Other).any fun pr ↦ pr.1 == p0) = true := by
  decide

private lemma check_t2_disjoint :
    h0Cands.all (fun p0 ↦ h1MinusSigBits.all fun p1 ↦
      let p2 := bitAdd6 p0 p1
      p2 != 0 && dotZeroBit6 59 p2 && !dotZeroBit6 32 p2) = true := by decide

private lemma check_badex5Pairs_nonzero :
    badex5Pairs.all (fun pr ↦ pr.1 != 0 && pr.2 != 0 && pr.1 != pr.2) = true := by decide

private lemma check_badex5Pairs_cover :
    (List.finRange 32).all (fun k ↦ k == 0 || badex5Pairs.any fun pr ↦
      k == pr.1 || k == pr.2 || k == bitAdd5 pr.1 pr.2) = true := by decide

private lemma lineOtherBit6_spec (l : List (Fin 64 × Fin 64)) (p : Fin 64)
    (hl : ∀ pr ∈ l, pr.1 ≠ 0 ∧ pr.2 ≠ 0 ∧ pr.1 ≠ pr.2)
    (hex : ∃ pr ∈ l, p = pr.1 ∨ p = pr.2 ∨ p = bitAdd6 pr.1 pr.2) :
    ∃ e ∈ l,
      (p = e.1 ∨ p = e.2 ∨ p = bitAdd6 e.1 e.2) ∧
      (lineOtherBit6 l p = e.1 ∨ lineOtherBit6 l p = e.2 ∨
        lineOtherBit6 l p = bitAdd6 e.1 e.2) ∧
      lineOtherBit6 l p ≠ p ∧ lineOtherBit6 l p ≠ 0 := by
  induction l with
  | nil =>
    obtain ⟨pr, hmem, _⟩ := hex
    simp at hmem
  | cons hd tl ih =>
    have hhd := hl hd List.mem_cons_self
    by_cases hpa : p = hd.1
    · refine ⟨hd, List.mem_cons_self, Or.inl hpa, ?_⟩
      have hres : lineOtherBit6 (hd :: tl) p = hd.2 := by
        change (List.findSome? _ (hd :: tl)).getD 0 = hd.2
        have hcond : (if p == hd.1 then some hd.2 else if p == hd.2 then some hd.1
            else if p == bitAdd6 hd.1 hd.2 then some hd.1 else none) = some hd.2 := by
          rw [beq_iff_eq.mpr hpa]; rfl
        rw [List.findSome?_cons, hcond]; rfl
      rw [hres]
      exact ⟨Or.inr (Or.inl rfl), hpa ▸ hhd.2.2.symm, hhd.2.1⟩
    · by_cases hpb : p = hd.2
      · refine ⟨hd, List.mem_cons_self, Or.inr (Or.inl hpb), ?_⟩
        have hres : lineOtherBit6 (hd :: tl) p = hd.1 := by
          change (List.findSome? _ (hd :: tl)).getD 0 = hd.1
          have hcond : (if p == hd.1 then some hd.2 else if p == hd.2 then some hd.1
              else if p == bitAdd6 hd.1 hd.2 then some hd.1 else none) = some hd.1 := by
            rw [beq_false_of_ne hpa, beq_iff_eq.mpr hpb]; rfl
          rw [List.findSome?_cons, hcond]; rfl
        rw [hres]
        exact ⟨Or.inl rfl, hpb ▸ hhd.2.2, hhd.1⟩
      · by_cases hpc : p = bitAdd6 hd.1 hd.2
        · have hne_ca : hd.1 ≠ bitAdd6 hd.1 hd.2 := fun h ↦ hhd.2.1 (Fin.ext (by
            have h1 := congrArg Fin.val h
            simp only [bitAdd6_val] at h1
            have h2 := congrArg (hd.1.1 ^^^ ·) h1
            rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
            exact h2.symm))
          refine ⟨hd, List.mem_cons_self, Or.inr (Or.inr hpc), ?_⟩
          have hres : lineOtherBit6 (hd :: tl) p = hd.1 := by
            change (List.findSome? _ (hd :: tl)).getD 0 = hd.1
            have hcond : (if p == hd.1 then some hd.2 else if p == hd.2 then some hd.1
                else if p == bitAdd6 hd.1 hd.2 then some hd.1 else none) = some hd.1 := by
              rw [beq_false_of_ne hpa, beq_false_of_ne hpb, beq_iff_eq.mpr hpc]; rfl
            rw [List.findSome?_cons, hcond]; rfl
          rw [hres]
          exact ⟨Or.inl rfl, hpc ▸ hne_ca, hhd.1⟩
        · have hex_tl : ∃ pr ∈ tl, p = pr.1 ∨ p = pr.2 ∨ p = bitAdd6 pr.1 pr.2 := by
            obtain ⟨pr, hmem, hpr⟩ := hex
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · rcases hpr with h | h | h
              exacts [absurd h hpa, absurd h hpb, absurd h hpc]
            · exact ⟨pr, hmem', hpr⟩
          obtain ⟨e, he_mem, hpe, hqe, hqp, hq0⟩ :=
            ih (fun pr hpr ↦ hl pr (List.mem_cons_of_mem _ hpr)) hex_tl
          have hcons : lineOtherBit6 (hd :: tl) p = lineOtherBit6 tl p := by
            change (List.findSome? _ (hd :: tl)).getD 0 = (List.findSome? _ tl).getD 0
            have hcond : (if p == hd.1 then some hd.2 else if p == hd.2 then some hd.1
                else if p == bitAdd6 hd.1 hd.2 then some hd.1 else none) = none := by
              rw [beq_false_of_ne hpa, beq_false_of_ne hpb, beq_false_of_ne hpc]; rfl
            rw [List.findSome?_cons, hcond]
          rw [hcons]
          exact ⟨e, List.mem_cons_of_mem _ he_mem, hpe, hqe, hqp, hq0⟩

private lemma mappedPairs_lineOtherBit6_spec {m : Fin 96} {t : Fin 16}
    {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {eqv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] H}
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {phi : BitMat56}
    (hφ_def : φ = H.subtype.comp eqv.toLinearMap)
    (hφ : ∀ v, vec6Equiv (φ v) = phi.vecMul (vec5Equiv v))
    (hφ_inj : Function.Injective φ)
    {p : Fin 64} (hp_nz : p ≠ 0) (hpH : vec6Equiv.symm p ∈ H) :
    let q := lineOtherBit6 (mappedPairs m t phi) p
    ∃ e ∈ mappedPairs m t phi,
      (p = e.1 ∨ p = e.2 ∨ p = bitAdd6 e.1 e.2) ∧
      (q = e.1 ∨ q = e.2 ∨ q = bitAdd6 e.1 e.2) ∧
      q ≠ p ∧ q ≠ 0 := by
  have hlin (k : Fin 32) :
      φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k))) :=
    vec6Equiv.injective (by
      rw [hφ, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
        vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m),
        vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
  have hl_nz : ∀ pr ∈ mappedPairs m t phi, pr.1 ≠ 0 ∧ pr.2 ≠ 0 ∧ pr.1 ≠ pr.2 := by
    intro pr hpr
    change pr ∈ badex5Pairs.map _ at hpr
    rw [List.mem_map] at hpr
    obtain ⟨q5, hq5, rfl⟩ := hpr
    have hq_nz := List.all_eq_true.mp check_badex5Pairs_nonzero q5 hq5
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq_nz
    let f := φ.comp (rowEquiv (m96GL m * t16GL t)).toLinearMap
    have hf_inj : Function.Injective f := hφ_inj.comp (rowEquiv (m96GL m * t16GL t)).injective
    have hf1 : vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.1))) =
        f (vec5Equiv.symm q5.1) := (hlin q5.1).symm
    have hf2 : vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.2))) =
        f (vec5Equiv.symm q5.2) := (hlin q5.2).symm
    refine ⟨fun h0 ↦ symm_bit5_ne_zero hq_nz.1.1 (hf_inj (by
        dsimp only at h0
        rw [← hf1, h0, show vec6Equiv.symm (0 : Fin 64) = 0 from by decide, map_zero])),
      fun h0 ↦ symm_bit5_ne_zero hq_nz.1.2 (hf_inj (by
        dsimp only at h0
        rw [← hf2, h0, show vec6Equiv.symm (0 : Fin 64) = 0 from by decide, map_zero])),
      fun heq ↦ hq_nz.2 (vec5Equiv.symm.injective (hf_inj (by
        dsimp only at heq
        rw [← hf1, ← hf2, heq])))⟩
  let u5 : Fin 5 → ZMod 2 :=
    (rowEquiv (m96GL m * t16GL t)).symm (eqv.symm ⟨vec6Equiv.symm p, hpH⟩)
  have hu5_img : φ (rowEquiv (m96GL m * t16GL t) u5) = vec6Equiv.symm p := by
    rw [hφ_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, eqv.apply_symm_apply]; rfl
  let k5 : Fin 32 := vec5Equiv u5
  have hk5_nz : k5 ≠ 0 := fun hk0 ↦ symm_bit6_ne_zero hp_nz (by
    rw [← hu5_img, show u5 = 0 from (vec5Equiv_eq_zero_iff u5).mp hk0, map_zero, map_zero])
  have hcov := List.all_eq_true.mp check_badex5Pairs_cover k5 (List.mem_finRange _)
  have hk5b : (k5 == 0) = false := beq_false_of_ne hk5_nz
  rw [hk5b, Bool.false_or] at hcov
  obtain ⟨q5, hq5_mem, hq5_cond⟩ := List.any_eq_true.mp hcov
  simp only [Bool.or_eq_true, beq_iff_eq] at hq5_cond
  have hpair_eq : p = phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k5)) := by
    have h1 := hlin k5
    rw [vec5Equiv.symm_apply_apply, hu5_img] at h1
    have h2 := congrArg vec6Equiv h1
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at h2
  have hex : ∃ pr ∈ mappedPairs m t phi, p = pr.1 ∨ p = pr.2 ∨ p = bitAdd6 pr.1 pr.2 := by
    refine ⟨(phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.1)),
      phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.2))),
      List.mem_map.mpr ⟨q5, hq5_mem, rfl⟩, ?_⟩
    have hadd5 : vec5Equiv.symm (bitAdd5 q5.1 q5.2) =
        vec5Equiv.symm q5.1 + vec5Equiv.symm q5.2 :=
      vec5Equiv.injective (by simp [vec5Equiv_add])
    rcases hq5_cond with (hk1 | hk2) | hk3
    · left; rw [hpair_eq, hk1]
    · right; left; rw [hpair_eq, hk2]
    · right; right
      have hlin3 : vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k5))) =
          vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.1))) +
          vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q5.2))) := by
        rw [← hlin, ← hlin, ← hlin, hk3, hadd5, map_add, map_add]
      have hbit3 := congrArg vec6Equiv hlin3
      simp only [vec6Equiv.apply_symm_apply, vec6Equiv_add] at hbit3
      rwa [hpair_eq]
  exact lineOtherBit6_spec (mappedPairs m t phi) p hl_nz hex

/-- Push a `bitInLine6` relation into membership of `vec6Equiv.symm z ∈ line6OfBits a b`. -/
lemma mem_line6OfBits_of_bitInLine6 {a b z : Fin 64}
    (hz : z = a ∨ z = b ∨ z = bitAdd6 a b) : vec6Equiv.symm z ∈ line6OfBits a b := by
  rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply, bitInLine6_eq]
  right; simp only [Bool.or_eq_true, beq_iff_eq]
  simpa [or_assoc] using hz

private lemma bitAdd6_self (a : Fin 64) : bitAdd6 a a = 0 :=
  Fin.ext (by simp [bitAdd6_val])
private lemma bitAdd6_comm (a b : Fin 64) : bitAdd6 a b = bitAdd6 b a :=
  Fin.ext (by simp [bitAdd6_val, Nat.xor_comm])
private lemma bitAdd6_assoc (a b c : Fin 64) :
    bitAdd6 (bitAdd6 a b) c = bitAdd6 a (bitAdd6 b c) :=
  Fin.ext (by simp [bitAdd6_val, Nat.xor_assoc])
private lemma bitAdd6_zero (a : Fin 64) : bitAdd6 a 0 = a :=
  Fin.ext (by simp [bitAdd6_val])
private lemma bitAdd6_cancel_left (a b : Fin 64) : bitAdd6 a (bitAdd6 a b) = b := by
  rw [← bitAdd6_assoc, bitAdd6_self, bitAdd6_comm, bitAdd6_zero]

private lemma mem_sig0Bits_of_dotZero {k : Fin 64} (hk : k ≠ 0)
    (h32 : dotZeroBit6 32 k = true) (h27 : dotZeroBit6 27 k = true) : k ∈ sig0Bits := by
  have hd := List.all_eq_true.mp check_sig0Bits_complete k (List.mem_finRange _)
  have hk_ne : (k != 0) = true := bne_iff_ne.mpr hk
  rw [hk_ne, h32, h27] at hd
  simpa using hd

private lemma third_line_extra_not_in_mask {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub)
    {l_E l_side : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hlE : l_E ∈ E) (hlside : l_side ∈ E)
    {p q u : Fin 64} (hp_nz : p ≠ 0) (hu_ne : q ≠ u) (hpqu : p ≠ bitAdd6 q u)
    (hpE : vec6Equiv.symm p ∈ l_E) (huE : vec6Equiv.symm u ∈ l_E)
    (hps : vec6Equiv.symm p ∈ l_side) (hqs : vec6Equiv.symm q ∈ l_side)
    (h0_case : ¬ (vec6Equiv.symm p ∈ h0Sub ∧ vec6Equiv.symm (bitAdd6 q u) ∈ h0Sub))
    (h1_case : ¬ (vec6Equiv.symm p ∈ h1Sub ∧ vec6Equiv.symm (bitAdd6 q u) ∈ h1Sub))
    (h2_case : ¬ (vec6Equiv.symm p ∈ h2Sub ∧ vec6Equiv.symm (bitAdd6 q u) ∈ h2Sub)) :
    inMask (badXMask m1 m2 t2) (bitAdd6 q u) = false := by
  have hmemE : line6OfBits p (bitAdd6 q u) ∈ E :=
    third_line_mem_of_two hE.isRegular hlside hlE hp_nz hu_ne hpqu hps hqs hpE huE
  have hqu_nz : bitAdd6 q u ≠ 0 := fun h ↦ hu_ne (by
    have h1 := congrArg (bitAdd6 q) h
    rw [bitAdd6_cancel_left, bitAdd6_zero] at h1; exact h1.symm)
  have hp_mem : vec6Equiv.symm p ∈ line6OfBits p (bitAdd6 q u) :=
    mem_line6OfBits_of_bitInLine6 (Or.inl rfl)
  have hqu_mem : vec6Equiv.symm (bitAdd6 q u) ∈ line6OfBits p (bitAdd6 q u) :=
    mem_line6OfBits_of_bitInLine6 (Or.inr (Or.inl rfl))
  have hn_le0 : ¬ line6OfBits p (bitAdd6 q u) ≤ h0Sub := fun h ↦
    h0_case ⟨h hp_mem, h hqu_mem⟩
  have hn_le1 : ¬ line6OfBits p (bitAdd6 q u) ≤ h1Sub := fun h ↦
    h1_case ⟨h hp_mem, h hqu_mem⟩
  have hn_le2 : ¬ line6OfBits p (bitAdd6 q u) ≤ h2Sub := fun h ↦
    h2_case ⟨h hp_mem, h hqu_mem⟩
  exact inMask_badXMask_contradiction hE hH0 hH1 hH2 hmemE hn_le0 hn_le1 hn_le2 hqu_nz hqu_mem

/-- Vector-bit addition helper in $\mathbb{F}_2^6$. -/
lemma vec6_add_symm (a b : Fin 64) :
    vec6Equiv.symm (bitAdd6 a b) = vec6Equiv.symm a + vec6Equiv.symm b :=
  vec6Equiv.injective (by simp [vec6Equiv_add])

private lemma not_mem_pair_add_of_mem_left {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {p q u : Fin 64} (hq : vec6Equiv.symm q ∈ H) (hu : vec6Equiv.symm u ∉ H) :
    ¬ (vec6Equiv.symm p ∈ H ∧ vec6Equiv.symm (bitAdd6 q u) ∈ H) :=
  fun ⟨_, hqu⟩ ↦ hu (by
    have hsum : vec6Equiv.symm u = vec6Equiv.symm (bitAdd6 q u) - vec6Equiv.symm q := by
      rw [vec6_add_symm]; abel
    rw [hsum]; exact H.sub_mem hqu hq)

private lemma not_mem_pair_add_of_not_mem_left {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {p q u : Fin 64} (hp : vec6Equiv.symm p ∉ H) :
    ¬ (vec6Equiv.symm p ∈ H ∧ vec6Equiv.symm (bitAdd6 q u) ∈ H) :=
  fun ⟨h, _⟩ ↦ hp h

private lemma check_e_mem_goodPairsList_helper (m1 m2 : Fin 96) (t2 : Fin 16)
    {p0 q0 p1 q1 p2 q2 : Fin 64}
    (hp0 : (p0, q0) ∈ h0Cands.zip h0Other)
    (hp1 : p1 ∈ h1MinusSigBits) (hq1 : q1 = lineOtherBit6 (mappedPairs m1 0 phi1BitMat) p1)
    (hp2 : p2 = bitAdd6 p0 p1) (hq2 : q2 = lineOtherBit6 (mappedPairs m2 t2 phi2BitMat) p2)
    (hm_p1 : inMask (badXMask m1 m2 t2) p1 = false)
    (hm_p2 : inMask (badXMask m1 m2 t2) p2 = false)
    (hm_t0a : inMask (badXMask m1 m2 t2) (bitAdd6 q0 p1) = false)
    (hm_t0b : inMask (badXMask m1 m2 t2) (bitAdd6 q0 p2) = false)
    (hm_t1a : inMask (badXMask m1 m2 t2) (bitAdd6 q1 p0) = false)
    (hm_t1b : inMask (badXMask m1 m2 t2) (bitAdd6 q1 p2) = false)
    (hm_t2a : inMask (badXMask m1 m2 t2) (bitAdd6 q2 p0) = false)
    (hm_t2b : inMask (badXMask m1 m2 t2) (bitAdd6 q2 p1) = false) :
    (p0, p1) ∈ goodPairsList m1 m2 t2 := by
  dsimp only [goodPairsList]
  rw [List.mem_flatMap]
  refine ⟨(p0, q0), hp0, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(p1, q1), List.mem_map.mpr ⟨p1, hp1, by rw [hq1]⟩, ?_⟩
  simp only [hm_p1, Bool.false_eq_true, ↓reduceIte, ← hp2, hm_p2, hm_t0a, hm_t0b, hm_t1a, hm_t1b,
    ← hq2, hm_t2a, hm_t2b, Bool.or_self]

/-- Every extra line `e ∈ E \ (L0 ∪ L1 ∪ L2)` of a $(6, 2, 1, 0; 2)$ $q$-Deza graph in standard
position belongs to `goodLinesSet m1 m2 t2`. -/
theorem mem_goodLinesSet_of_extra {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub)
    {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (heE : e ∈ E)
    (hnot0 : e ∉ badex6Lines) (hnot1 : e ∉ mappedBadexLines m1 0 phi1Sub)
    (hnot2 : e ∉ mappedBadexLines m2 t2 phi2Sub) :
    e ∈ goodLinesSet m1 m2 t2 := by
  have hn0 : ¬ e ≤ h0Sub := fun h ↦ hnot0 (hH0 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, h⟩)
  have hn1 : ¬ e ≤ h1Sub := fun h ↦ hnot1 (hH1 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, h⟩)
  have hn2 : ¬ e ≤ h2Sub := fun h ↦ hnot2 (hH2 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, h⟩)
  have he2 : Module.finrank (ZMod 2) e = 2 := hE.isSubspaceGraph.finrank_eq heE
  obtain ⟨p0, hp0_nz, hp0_e, hp0_h0⟩ := exists_nonzero_mem_inter he2 finrank_h0Sub hn0
  obtain ⟨p1, hp1_nz, hp1_e, hp1_h1⟩ := exists_nonzero_mem_inter he2 finrank_h1Sub hn1
  have hm_p0 : inMask (badXMask m1 m2 t2) p0 = false :=
    inMask_badXMask_contradiction hE hH0 hH1 hH2 heE hn0 hn1 hn2 hp0_nz hp0_e
  have hm_p1 : inMask (badXMask m1 m2 t2) p1 = false :=
    inMask_badXMask_contradiction hE hH0 hH1 hH2 heE hn0 hn1 hn2 hp1_nz hp1_e
  have hbad_mem_false : ∀ {k : Fin 64},
      inMask (badXMask m1 m2 t2) k = false →
      k ∉ sig0Bits ∧ k ∉ badexQBits64 := fun {k} hm ↦ by
    refine ⟨fun hsig ↦ ?_, fun hq0 ↦ ?_⟩
    · have htrue : inMask (badXMask m1 m2 t2) k = true := by
        have h1 := inMask_of_mem_list (sig0Bits ++ badexQBits64 ++
          mappedQ m1 0 phi1BitMat ++ mappedQ m2 t2 phi2BitMat) k (by simp [hsig])
        simpa [badXMask, badexQBits64, List.append_assoc] using h1
      rw [hm] at htrue; exact Bool.noConfusion htrue
    · have htrue : inMask (badXMask m1 m2 t2) k = true := by
        have h1 := inMask_of_mem_list (sig0Bits ++ badexQBits64 ++
          mappedQ m1 0 phi1BitMat ++ mappedQ m2 t2 phi2BitMat) k (by simp [hq0])
        simpa [badXMask, badexQBits64, List.append_assoc] using h1
      rw [hm] at htrue; exact Bool.noConfusion htrue
  have hp01_ne : p0 ≠ p1 := fun h ↦ by
    subst h
    have hz32 : dotZeroBit6 32 p0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact hp0_h0
    have hz27 : dotZeroBit6 27 p0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]; exact hp1_h1
    exact (hbad_mem_false hm_p0).1 (mem_sig0Bits_of_dotZero hp0_nz hz32 hz27)
  have he_eq : line6OfBits p0 p1 = e :=
    line6OfBits_eq_sup_of_mem he2 hp0_nz hp1_nz hp01_ne hp0_e hp1_e
  let p2 := bitAdd6 p0 p1
  have hp2_e : vec6Equiv.symm p2 ∈ e := (vec6_add_symm p0 p1) ▸ e.add_mem hp0_e hp1_e
  have hp2_nz : p2 ≠ 0 := fun h ↦ hp01_ne (by
    have h1 := congrArg (bitAdd6 p0) h
    rw [bitAdd6_cancel_left, bitAdd6_zero] at h1; exact h1.symm)
  have hm_p2 : inMask (badXMask m1 m2 t2) p2 = false :=
    inMask_badXMask_contradiction hE hH0 hH1 hH2 heE hn0 hn1 hn2 hp2_nz hp2_e
  have hp0_cands : p0 ∈ h0Cands := by
    have hnot_sig : dotZeroBit6 27 p0 = false := Bool.eq_false_iff.mpr fun hz27 ↦ by
      have hz32 : dotZeroBit6 32 p0 = true := by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact hp0_h0
      exact (hbad_mem_false hm_p0).1 (mem_sig0Bits_of_dotZero hp0_nz hz32 hz27)
    have hnot_q0 : decide (p0 ∈ badexQBits64) = false :=
      decide_eq_false (hbad_mem_false hm_p0).2
    have hz32 : dotZeroBit6 32 p0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact hp0_h0
    have hd := List.all_eq_true.mp check_h0Cands_complete p0 (List.mem_finRange _)
    have hp0b : (p0 != 0) = true := bne_iff_ne.mpr hp0_nz
    rw [hp0b, hz32, hnot_sig, hnot_q0] at hd
    simpa using hd
  have hp1_cands : p1 ∈ h1MinusSigBits := by
    have hnot_sig : dotZeroBit6 32 p1 = false := Bool.eq_false_iff.mpr fun hz32 ↦ by
      have hz27 : dotZeroBit6 27 p1 = true := by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]; exact hp1_h1
      exact (hbad_mem_false hm_p1).1 (mem_sig0Bits_of_dotZero hp1_nz hz32 hz27)
    have hz27 : dotZeroBit6 27 p1 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]; exact hp1_h1
    have hd := List.all_eq_true.mp check_h1MinusSigBits_complete p1 (List.mem_finRange _)
    rw [hz27, hnot_sig] at hd
    simpa using hd
  have hp2_prop := List.all_eq_true.mp (List.all_eq_true.mp check_t2_disjoint p0 hp0_cands)
    p1 hp1_cands
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp2_prop
  have hp2_h2_dot : dotZeroBit6 59 p2 = true := hp2_prop.1.2
  have hp2_n0_dot : dotZeroBit6 32 p2 = false := by
    simpa using hp2_prop.2
  have hp2_h2 : vec6Equiv.symm p2 ∈ h2Sub := by
    rw [h2Sub_def, mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff]
    simpa [vec6Equiv.apply_symm_apply] using hp2_h2_dot
  have hp0_nh1 : vec6Equiv.symm p0 ∉ h1Sub := fun h ↦ by
    have hz27 : dotZeroBit6 27 p0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]; exact h
    have hz32 : dotZeroBit6 32 p0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact hp0_h0
    exact (hbad_mem_false hm_p0).1 (mem_sig0Bits_of_dotZero hp0_nz hz32 hz27)
  have hp0_nh2 : vec6Equiv.symm p0 ∉ h2Sub := fun h ↦ by
    have hs : vec6Equiv.symm p0 ∈ sigma0Sub := by
      rw [← h0Sub_inf_h2Sub]; exact ⟨hp0_h0, h⟩
    exact hp0_nh1 (sigma0Sub_def ▸ hs).2
  have hp1_nh0 : vec6Equiv.symm p1 ∉ h0Sub := fun h ↦ by
    have hz32 : dotZeroBit6 32 p1 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact h
    have hz27 : dotZeroBit6 27 p1 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]; exact hp1_h1
    exact (hbad_mem_false hm_p1).1 (mem_sig0Bits_of_dotZero hp1_nz hz32 hz27)
  have hp1_nh2 : vec6Equiv.symm p1 ∉ h2Sub := fun h ↦ by
    have hs : vec6Equiv.symm p1 ∈ sigma0Sub := by
      rw [← h1Sub_inf_h2Sub]; exact ⟨hp1_h1, h⟩
    exact hp1_nh0 (sigma0Sub_def ▸ hs).1
  have hp2_nh0 : vec6Equiv.symm p2 ∉ h0Sub := fun h ↦ by
    have hz32 : dotZeroBit6 32 p2 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]; exact h
    rw [hz32] at hp2_n0_dot; exact Bool.noConfusion hp2_n0_dot
  have hp2_nh1 : vec6Equiv.symm p2 ∉ h1Sub := fun h ↦ by
    have hs : vec6Equiv.symm p2 ∈ sigma0Sub := by
      rw [← h1Sub_inf_h2Sub]; exact ⟨h, hp2_h2⟩
    exact hp2_nh0 (sigma0Sub_def ▸ hs).1
  have hzip_ex := List.any_eq_true.mp (List.all_eq_true.mp check_h0Cands_mem_zip p0 hp0_cands)
  obtain ⟨pr0, hpr0_zip, hpr0_eq⟩ := hzip_ex
  have hp0_eq_pr0 : p0 = pr0.1 := (beq_iff_eq.mp hpr0_eq).symm
  let q0 := pr0.2
  have hpr0_zip' : (p0, q0) ∈ h0Cands.zip h0Other := by
    have : pr0 = (p0, q0) := by ext1 <;> [exact hp0_eq_pr0.symm; rfl]
    rwa [← this]
  have hpr0_spec := List.all_eq_true.mp check_h0_zip_pair (p0, q0) hpr0_zip'
  simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at hpr0_spec
  obtain ⟨⟨⟨e0, he0_mem, he0_p0, he0_q0⟩, _⟩, _⟩ := hpr0_spec
  let l0 := line6OfBits e0.1 e0.2
  have hl0_E : l0 ∈ E := by
    have hmem0 : l0 ∈ badex6Lines := by
      rw [badex6Lines_eq_badex6Pairs]; exact ⟨e0, he0_mem, rfl⟩
    exact (mem_hyperplaneLines_iff.mp (hH0 ▸ hmem0)).1
  have hp0_l0 : vec6Equiv.symm p0 ∈ l0 :=
    mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc] using he0_p0)
  have hq0_l0 : vec6Equiv.symm q0 ∈ l0 :=
    mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc] using he0_q0)
  have hq0_h0 : vec6Equiv.symm q0 ∈ h0Sub := by
    have hmem0 : l0 ∈ badex6Lines := by
      rw [badex6Lines_eq_badex6Pairs]; exact ⟨e0, he0_mem, rfl⟩
    exact badex6Lines_subset_le_h0Sub hmem0 hq0_l0
  let q1 := lineOtherBit6 (mappedPairs m1 0 phi1BitMat) p1
  obtain ⟨e1, he1_mem, he1_p1, he1_q1, -, -⟩ :=
    mappedPairs_lineOtherBit6_spec (m := m1) (t := 0) phi1Sub_def vec6Equiv_phi1Sub
      phi1Sub_injective hp1_nz hp1_h1
  let l1 := line6OfBits e1.1 e1.2
  have hl1_mem1 : l1 ∈ mappedBadexLines m1 0 phi1Sub :=
    mappedPairs_subset_mappedBadexLines vec6Equiv_phi1Sub he1_mem
  have hl1_E : l1 ∈ E := (mem_hyperplaneLines_iff.mp (hH1 ▸ hl1_mem1)).1
  have hp1_l1 : vec6Equiv.symm p1 ∈ l1 := mem_line6OfBits_of_bitInLine6 he1_p1
  have hq1_l1 : vec6Equiv.symm q1 ∈ l1 := mem_line6OfBits_of_bitInLine6 he1_q1
  have hq1_h1 : vec6Equiv.symm q1 ∈ h1Sub :=
    (mem_hyperplaneLines_iff.mp (hH1 ▸ hl1_mem1)).2 hq1_l1
  let q2 := lineOtherBit6 (mappedPairs m2 t2 phi2BitMat) p2
  obtain ⟨e2, he2_mem, he2_p2, he2_q2, -, -⟩ :=
    mappedPairs_lineOtherBit6_spec (m := m2) (t := t2) phi2Sub_def vec6Equiv_phi2Sub
      phi2Sub_injective hp2_nz hp2_h2
  let l2 := line6OfBits e2.1 e2.2
  have hl2_mem2 : l2 ∈ mappedBadexLines m2 t2 phi2Sub :=
    mappedPairs_subset_mappedBadexLines vec6Equiv_phi2Sub he2_mem
  have hl2_E : l2 ∈ E := (mem_hyperplaneLines_iff.mp (hH2 ▸ hl2_mem2)).1
  have hp2_l2 : vec6Equiv.symm p2 ∈ l2 := mem_line6OfBits_of_bitInLine6 he2_p2
  have hq2_l2 : vec6Equiv.symm q2 ∈ l2 := mem_line6OfBits_of_bitInLine6 he2_q2
  have hq2_h2 : vec6Equiv.symm q2 ∈ h2Sub :=
    (mem_hyperplaneLines_iff.mp (hH2 ▸ hl2_mem2)).2 hq2_l2
  have hq0_ne_p1 : q0 ≠ p1 := fun h ↦ hp1_nh0 (h ▸ hq0_h0)
  have hq0_ne_p2 : q0 ≠ p2 := fun h ↦ hp2_nh0 (h ▸ hq0_h0)
  have hq1_ne_p0 : q1 ≠ p0 := fun h ↦ hp0_nh1 (h ▸ hq1_h1)
  have hq1_ne_p2 : q1 ≠ p2 := fun h ↦ hp2_nh1 (h ▸ hq1_h1)
  have hq2_ne_p0 : q2 ≠ p0 := fun h ↦ hp0_nh2 (h ▸ hq2_h2)
  have hq2_ne_p1 : q2 ≠ p1 := fun h ↦ hp1_nh2 (h ▸ hq2_h2)
  have hp0_ne_q0p1 : p0 ≠ bitAdd6 q0 p1 := fun h ↦ by
    have hq0_p2 : q0 = p2 := by
      have hx := congrArg (bitAdd6 p1) h
      rw [bitAdd6_comm q0 p1, bitAdd6_cancel_left] at hx
      exact hx.symm.trans (bitAdd6_comm p1 p0)
    exact hq0_ne_p2 hq0_p2
  have hp0_ne_q0p2 : p0 ≠ bitAdd6 q0 p2 := fun h ↦ by
    have hq0_p1 : q0 = p1 := by
      have hx := congrArg (bitAdd6 p2) h
      rw [bitAdd6_comm q0 p2, bitAdd6_cancel_left] at hx
      dsimp [p2] at hx
      rw [bitAdd6_comm p0 p1, bitAdd6_assoc, bitAdd6_self, bitAdd6_zero] at hx
      exact hx.symm
    exact hq0_ne_p1 hq0_p1
  have hp1_ne_q1p0 : p1 ≠ bitAdd6 q1 p0 := fun h ↦ by
    have hq1_p2 : q1 = p2 := by
      have hx := congrArg (bitAdd6 p0) h
      rw [bitAdd6_comm q1 p0, bitAdd6_cancel_left] at hx; exact hx.symm
    exact hq1_ne_p2 hq1_p2
  have hp1_ne_q1p2 : p1 ≠ bitAdd6 q1 p2 := fun h ↦ by
    have hq1_p0 : q1 = p0 := by
      have hx := congrArg (bitAdd6 p2) h
      rw [bitAdd6_comm q1 p2, bitAdd6_cancel_left] at hx
      dsimp [p2] at hx
      rw [bitAdd6_assoc, bitAdd6_self, bitAdd6_zero] at hx
      exact hx.symm
    exact hq1_ne_p0 hq1_p0
  have hp2_ne_q2p0 : p2 ≠ bitAdd6 q2 p0 := fun h ↦ by
    have hq2_p1 : q2 = p1 := by
      have hx := congrArg (bitAdd6 p0) h
      rw [bitAdd6_comm q2 p0, bitAdd6_cancel_left, bitAdd6_cancel_left] at hx; exact hx.symm
    exact hq2_ne_p1 hq2_p1
  have hp2_ne_q2p1 : p2 ≠ bitAdd6 q2 p1 := fun h ↦ by
    have hq2_p0 : q2 = p0 := by
      have hx := congrArg (bitAdd6 p1) h
      rw [bitAdd6_comm q2 p1, bitAdd6_cancel_left] at hx
      dsimp [p2] at hx
      rw [bitAdd6_comm p1 (bitAdd6 p0 p1), bitAdd6_assoc, bitAdd6_self, bitAdd6_zero] at hx
      exact hx.symm
    exact hq2_ne_p0 hq2_p0
  have hm_t0a : inMask (badXMask m1 m2 t2) (bitAdd6 q0 p1) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl0_E hp0_nz hq0_ne_p1 hp0_ne_q0p1
      hp0_e hp1_e hp0_l0 hq0_l0
      (not_mem_pair_add_of_mem_left hq0_h0 hp1_nh0)
      (not_mem_pair_add_of_not_mem_left hp0_nh1)
      (not_mem_pair_add_of_not_mem_left hp0_nh2)
  have hm_t0b : inMask (badXMask m1 m2 t2) (bitAdd6 q0 p2) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl0_E hp0_nz hq0_ne_p2 hp0_ne_q0p2
      hp0_e hp2_e hp0_l0 hq0_l0
      (not_mem_pair_add_of_mem_left hq0_h0 hp2_nh0)
      (not_mem_pair_add_of_not_mem_left hp0_nh1)
      (not_mem_pair_add_of_not_mem_left hp0_nh2)
  have hm_t1a : inMask (badXMask m1 m2 t2) (bitAdd6 q1 p0) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl1_E hp1_nz hq1_ne_p0 hp1_ne_q1p0
      hp1_e hp0_e hp1_l1 hq1_l1
      (not_mem_pair_add_of_not_mem_left hp1_nh0)
      (not_mem_pair_add_of_mem_left hq1_h1 hp0_nh1)
      (not_mem_pair_add_of_not_mem_left hp1_nh2)
  have hm_t1b : inMask (badXMask m1 m2 t2) (bitAdd6 q1 p2) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl1_E hp1_nz hq1_ne_p2 hp1_ne_q1p2
      hp1_e hp2_e hp1_l1 hq1_l1
      (not_mem_pair_add_of_not_mem_left hp1_nh0)
      (not_mem_pair_add_of_mem_left hq1_h1 hp2_nh1)
      (not_mem_pair_add_of_not_mem_left hp1_nh2)
  have hm_t2a : inMask (badXMask m1 m2 t2) (bitAdd6 q2 p0) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl2_E hp2_nz hq2_ne_p0 hp2_ne_q2p0
      hp2_e hp0_e hp2_l2 hq2_l2
      (not_mem_pair_add_of_not_mem_left hp2_nh0)
      (not_mem_pair_add_of_not_mem_left hp2_nh1)
      (not_mem_pair_add_of_mem_left hq2_h2 hp0_nh2)
  have hm_t2b : inMask (badXMask m1 m2 t2) (bitAdd6 q2 p1) = false :=
    third_line_extra_not_in_mask hE hH0 hH1 hH2 heE hl2_E hp2_nz hq2_ne_p1 hp2_ne_q2p1
      hp2_e hp1_e hp2_l2 hq2_l2
      (not_mem_pair_add_of_not_mem_left hp2_nh0)
      (not_mem_pair_add_of_not_mem_left hp2_nh1)
      (not_mem_pair_add_of_mem_left hq2_h2 hp1_nh2)
  have hmem_pairs : (p0, p1) ∈ goodPairsList m1 m2 t2 :=
    check_e_mem_goodPairsList_helper m1 m2 t2 hpr0_zip' hp1_cands rfl rfl rfl
      hm_p1 hm_p2 hm_t0a hm_t0b hm_t1a hm_t1b hm_t2a hm_t2b
  rw [goodLinesSet_def]
  exact ⟨(p0, p1), hmem_pairs, he_eq⟩

/-- Every line in `goodLinesSet m1 m2 t2` is disjoint from the three hyperplane line sets. -/
lemma goodLinesSet_disjoint_hyperplanes (m1 m2 : Fin 96) (t2 : Fin 16) :
    ∀ e ∈ goodLinesSet m1 m2 t2,
      e ∉ badex6Lines ∧ e ∉ mappedBadexLines m1 0 phi1Sub ∧
        e ∉ mappedBadexLines m2 t2 phi2Sub := by
  intro e he
  rw [goodLinesSet_def] at he
  obtain ⟨pr, hpr, rfl⟩ := he
  have h_all : ∀ pr' ∈ goodPairsList m1 m2 t2,
      pr'.1 ∈ h0Cands ∧ pr'.2 ∈ h1MinusSigBits := by
    intro pr' hpr'
    dsimp only [goodPairsList] at hpr'
    rw [List.mem_flatMap] at hpr'
    obtain ⟨⟨a, q0⟩, haq, hfilt⟩ := hpr'
    rw [List.mem_filterMap] at hfilt
    obtain ⟨⟨b, q1⟩, hb, hif⟩ := hfilt
    have hp0_c := (List.of_mem_zip haq).1
    rw [List.mem_map] at hb
    obtain ⟨b', hb', hbb'⟩ := hb
    have hbeqb' : b = b' := (congrArg Prod.fst hbb').symm
    split_ifs at hif
    injection hif with hpair
    rw [← hpair]
    exact ⟨hp0_c, hbeqb' ▸ hb'⟩
  have h01 := h_all pr hpr
  have hmem_p0 : ¬ vec6Equiv.symm pr.1 ∈ h1Sub ∧ ¬ vec6Equiv.symm pr.1 ∈ h2Sub := by
    refine ⟨?_, ?_⟩
    · have hdec : h0Cands.all (fun k ↦ dotZeroBit6 32 k && !dotZeroBit6 27 k) = true := by decide
      have h := List.all_eq_true.mp hdec pr.1 h01.1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hm
      have hz27 : dotZeroBit6 27 pr.1 = true := by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]
        simpa [vec6Equiv.apply_symm_apply] using hm
      rw [hz27] at h; exact Bool.noConfusion h.2
    · have hdec : h0Cands.all (fun k ↦ dotZeroBit6 32 k && !dotZeroBit6 59 k) = true := by decide
      have h := List.all_eq_true.mp hdec pr.1 h01.1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hm
      have hz59 : dotZeroBit6 59 pr.1 = true := by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h2Sub_def]
        simpa [vec6Equiv.apply_symm_apply] using hm
      rw [hz59] at h; exact Bool.noConfusion h.2
  have hp1_nh0 : vec6Equiv.symm pr.2 ∉ h0Sub := by
    have hdec : h1MinusSigBits.all (fun k ↦ !dotZeroBit6 32 k) = true := by decide
    have h := List.all_eq_true.mp hdec pr.2 h01.2
    simp only [Bool.not_eq_true'] at h
    intro hm
    have hz32 : dotZeroBit6 32 pr.2 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]
      simpa [vec6Equiv.apply_symm_apply] using hm
    rw [hz32] at h; exact Bool.noConfusion h
  have hp0_mem : vec6Equiv.symm pr.1 ∈ line6OfBits pr.1 pr.2 :=
    mem_line6OfBits_of_bitInLine6 (Or.inl rfl)
  have hp1_mem : vec6Equiv.symm pr.2 ∈ line6OfBits pr.1 pr.2 :=
    mem_line6OfBits_of_bitInLine6 (Or.inr (Or.inl rfl))
  refine ⟨fun h0 ↦ hp1_nh0 (badex6Lines_subset_le_h0Sub h0 hp1_mem),
    fun h1 ↦ hmem_p0.1 (by
      rw [mappedBadexLines_def] at h1
      obtain ⟨e', -, heq⟩ := h1
      have hp0_map : vec6Equiv.symm pr.1 ∈ Submodule.map phi1Sub e' := heq ▸ hp0_mem
      obtain ⟨v, _, hv⟩ := hp0_map
      exact hv ▸ phi1Sub_mem_h1Sub v),
    fun h2 ↦ hmem_p0.2 (by
      rw [mappedBadexLines_def] at h2
      obtain ⟨e', -, heq⟩ := h2
      have hp0_map : vec6Equiv.symm pr.1 ∈ Submodule.map phi2Sub e' := heq ▸ hp0_mem
      obtain ⟨v, _, hv⟩ := hp0_map
      exact hv ▸ phi2Sub_mem_h2Sub v)⟩

end GoodLineInclusion

end Papers.arxiv_2405_13230
