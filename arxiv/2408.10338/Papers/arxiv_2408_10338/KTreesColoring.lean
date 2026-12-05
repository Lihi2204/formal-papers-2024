module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.KTreesIso

import Mathlib.Tactic.Linarith

/-!
# Correctness of LogSpace `k`-Tree Colouring Extension and Node Labels (Lemma 10, §4.2)

This module proves exact mathematical correctness of the deterministic logarithmic-space
`(k + 1)`-colouring extension and node-labelling routines from `KTreesLogSpace`
(`main.tex:636-672`):

* **Permutation codes (`idPermCode`, `isPermCode_iff`)**: bijection between valid base-`(k + 1)`
  permutation codes `isPermCode (k + 1) permCode = true` and proper `(k + 1)`-colourings of a
  `k`-tree `G` with `k + 1 ≤ Nat.card V` (`existsUnique_coloring_of_permCode`,
  `exists_permCode_of_coloring`).
* **Lemma 10 correctness (`kTreeVertColor_eq_chi`, `colorOf_kTreeColorList_eq`)**: the fuel-bounded
  upward ancestor walk `kTreeVertColor` computes `(χ v).val` for every `v ∈ bag(x)`, and
  `kTreeColorList k G permCode` reproduces `kTreeNodeLabel χ` at every node of `kTreeCliqueTree`.
-/

public section

namespace Papers.arxiv_2408_10338

open SimpleGraph Set Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Permutation Codes and Centre Lifting -/

/-- Canonical identity permutation code `0, 1, ..., m - 1` in base `m`. -/
@[expose]
def idPermCode (m : ℕ) : ℕ :=
  encodeTuple m m (fun i => i.1)

private theorem permDigitsDistinctAux_iff {m p j : ℕ} :
    ∀ {i : ℕ}, permDigitsDistinctAux i m p j = true ↔
      ∀ t < i, permDigit m p t ≠ permDigit m p j
  | 0 => by simp [permDigitsDistinctAux]
  | i + 1 => by
      simp only [permDigitsDistinctAux, Bool.and_eq_true, decide_eq_true_eq,
        permDigitsDistinctAux_iff]
      constructor
      · rintro ⟨h1, h2⟩ t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact h1 t hlt
        · exact h2
      · intro h
        exact ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h i (Nat.lt_succ_self i)⟩

private theorem permDigitsDistinct_iff {m p : ℕ} :
    ∀ {n : ℕ}, permDigitsDistinct n m p = true ↔
      ∀ i j, i < j → j < n → permDigit m p i ≠ permDigit m p j
  | 0 => by simp [permDigitsDistinct]
  | n + 1 => by
      simp only [permDigitsDistinct, Bool.and_eq_true, permDigitsDistinct_iff,
        permDigitsDistinctAux_iff]
      constructor
      · rintro ⟨h1, h2⟩ i j hij hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 i j hij hlt
        · exact h2 i hij
      · intro h
        exact ⟨fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj),
          fun i hi => h i n hi (Nat.lt_succ_self n)⟩

/-- Exact characterization of `isPermCode m p`: `p < m ^ m` and its `m` base-`m` digits are
pairwise distinct. -/
theorem isPermCode_iff {m p : ℕ} :
    isPermCode m p = true ↔
      p < m ^ m ∧ ∀ i j, i < m → j < m → i ≠ j → permDigit m p i ≠ permDigit m p j := by
  rw [isPermCode_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, permDigitsDistinct_iff]
  constructor
  · rintro ⟨hlt, hdist⟩
    refine ⟨hlt, fun i j hi hj hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdist i j h hj
    · exact (hdist j i h hi).symm
  · rintro ⟨hlt, hdist⟩
    exact ⟨hlt, fun i j hij hj => hdist i j (lt_trans hij hj) hj (Nat.ne_of_lt hij)⟩

/-- `idPermCode m` is strictly less than `m ^ m`. -/
theorem idPermCode_lt {m : ℕ} : idPermCode m < m ^ m :=
  encodeTuple_lt (fun i : Fin m => i.1) (fun i => i.2)

/-- `idPermCode m` is always a valid permutation code. -/
theorem idPermCode_isPermCode {m : ℕ} : isPermCode m (idPermCode m) = true := by
  rw [isPermCode_iff]
  refine ⟨idPermCode_lt, fun i j hi hj hij => ?_⟩
  have h1 : permDigit m (idPermCode m) i = i :=
    tupleDigit_encodeTuple (fun t : Fin m => t.1) (fun t => t.2) ⟨i, hi⟩
  have h2 : permDigit m (idPermCode m) j = j :=
    tupleDigit_encodeTuple (fun t : Fin m => t.1) (fun t => t.2) ⟨j, hj⟩
  rw [h1, h2]; exact hij

/-- Unique graph centre of the LogSpace-constructed clique tree `kTreeCliqueTreeGraph k G`. -/
theorem existsUnique_center_of_kTreeCliqueTreeGraph {k : ℕ} {G : Graph}
    (hG : G.induced.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices}) :
    ∃! R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices},
      IsGraphCenter (kTreeCliqueTreeGraph k G).induced R₀ := by
  classical
  let ψ := kTreeCliqueTreeGraphIso k G
  let _ : Fintype (KTreeNode G.induced k) := Fintype.ofEquiv _ ψ.toEquiv
  obtain ⟨R, hR, hRuniq⟩ := kTreeCliqueTree_existsUnique_center hG hcard
  refine ⟨ψ.symm R, (isGraphCenter_iso_iff ψ (ψ.symm R)).mp (by rwa [ψ.apply_symm_apply]),
    fun u hu => ?_⟩
  have hψu : ψ u = R := hRuniq (ψ u) ((isGraphCenter_iso_iff ψ u).mpr hu)
  rw [← hψu, ψ.symm_apply_apply]

/-! ### Part 2: Bijection Between Permutation Codes and Proper `(k + 1)`-Colourings -/

/-- For a valid permutation code `permCode`, there is a unique proper `(k + 1)`-colouring of
`G.induced` assigning the `j`-th vertex of centre `R₀` colour `permDigit (k + 1) permCode j`. -/
theorem existsUnique_coloring_of_permCode {k : ℕ} {G : Graph}
    (hG : G.induced.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices})
    (R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices})
    {permCode : ℕ} (hp : isPermCode (k + 1) permCode = true) :
    ∃! χ : G.induced.Coloring (Fin (k + 1)),
      let m := if R₀.1 % 2 = 0 then k + 1 else k
      ∀ v ∈ (kTreeCliqueTreeGraphIso k G R₀).1,
        (χ v).val = permDigit (k + 1) permCode
          (tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G v)) := by
  let ψ := kTreeCliqueTreeGraphIso k G
  let m := if R₀.1 % 2 = 0 then k + 1 else k
  have hm_le : m ≤ k + 1 := by dsimp only [m]; split_ifs <;> omega
  have hvalid : isValidCliqueCode m G (R₀.1 / 2) = true := by
    dsimp only [m]
    by_cases hev : R₀.1 % 2 = 0
    · simp only [hev, ↓reduceIte]; exact (kTreeCliqueTreeGraph_validCode k G R₀).1 hev
    · simp only [hev, ↓reduceIte]; exact (kTreeCliqueTreeGraph_validCode k G R₀).2 hev
  have hbag : (ψ R₀).1 = cliqueCodeSet m G (R₀.1 / 2) := by
    dsimp only [ψ, m]; rw [kTreeCliqueTreeGraphIso_bag_eq]; split_ifs <;> rfl
  obtain ⟨_, _, hmono, _⟩ := isValidCliqueCode_spec hvalid
  obtain ⟨_, hdist⟩ := isPermCode_iff.mp hp
  have hpos_spec : ∀ v ∈ (ψ R₀).1,
      tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G v) < m ∧
      tupleDigit G.vertices.length (R₀.1 / 2)
        (tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G v)) = firstVertOf G v := by
    intro v hv
    rw [hbag, mem_cliqueCodeSet_iff] at hv
    obtain ⟨j, hj, hdj⟩ := hv
    rw [← hdj, tupleDigitPos_spec hmono hj]
    exact ⟨hj, rfl⟩
  let π : (ψ R₀).1 → Fin (k + 1) := fun ⟨v, _⟩ =>
    ⟨permDigit (k + 1) permCode
        (tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G v)),
      Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hπ_inj : Function.Injective π := fun ⟨a, ha⟩ ⟨b, hb⟩ heq => by
    have hval := congrArg Fin.val heq
    dsimp only [π] at hval
    have ha' := hpos_spec a ha
    have hb' := hpos_spec b hb
    have hpos_eq : tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G a) =
        tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G b) := by
      by_contra hne
      exact hdist _ _ (lt_of_lt_of_le ha'.1 hm_le) (lt_of_lt_of_le hb'.1 hm_le) hne hval
    exact Subtype.ext (firstVertOf_injective G (by rw [← ha'.2, hpos_eq, hb'.2]))
  obtain ⟨χ, hχ, hχuniq⟩ := existsUnique_coloring_extending hG hcard (ψ R₀) π hπ_inj
  refine ⟨χ, fun v hv => congrArg Fin.val (hχ ⟨v, hv⟩), fun χ' hχ' => hχuniq χ' fun ⟨v, hv⟩ =>
    Fin.ext (hχ' v hv)⟩

/-- Every proper `(k + 1)`-colouring `χ` of `G.induced` arises from some valid permutation code
`permCode` on the centre `R₀`. -/
theorem exists_permCode_of_coloring {k : ℕ} {G : Graph}
    (R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices})
    (χ : G.induced.Coloring (Fin (k + 1))) :
    ∃ permCode, isPermCode (k + 1) permCode = true ∧
      let m := if R₀.1 % 2 = 0 then k + 1 else k
      ∀ v ∈ (kTreeCliqueTreeGraphIso k G R₀).1,
        (χ v).val = permDigit (k + 1) permCode
          (tupleDigitPos m G.vertices.length (R₀.1 / 2) (firstVertOf G v)) := by
  let ψ := kTreeCliqueTreeGraphIso k G
  let m := if R₀.1 % 2 = 0 then k + 1 else k
  have hvalid : isValidCliqueCode m G (R₀.1 / 2) = true := by
    dsimp only [m]
    by_cases hev : R₀.1 % 2 = 0
    · simp only [hev, ↓reduceIte]; exact (kTreeCliqueTreeGraph_validCode k G R₀).1 hev
    · simp only [hev, ↓reduceIte]; exact (kTreeCliqueTreeGraph_validCode k G R₀).2 hev
  have hbag : (ψ R₀).1 = cliqueCodeSet m G (R₀.1 / 2) := by
    dsimp only [ψ, m]; rw [kTreeCliqueTreeGraphIso_bag_eq]; split_ifs <;> rfl
  obtain ⟨_, hfirst, hmono, _⟩ := isValidCliqueCode_spec hvalid
  have hcol_vec : ∃ f : Fin (k + 1) → ℕ,
      (∀ i, f i < k + 1) ∧ Function.Injective f ∧
      ∀ (j : ℕ) (hj : j < m),
        f ⟨j, by dsimp only [m] at hj; split_ifs at hj <;> omega⟩ =
          (χ (vertOfFirstIdx G (hfirst j hj))).val := by
    by_cases hev : R₀.1 % 2 = 0
    · have hi' : ∀ i : Fin (k + 1), i.1 < m := fun i => by
        dsimp only [m]; simp only [hev, ↓reduceIte]; exact i.isLt
      refine ⟨fun i => (χ (vertOfFirstIdx G (hfirst i.1 (hi' i)))).val,
        fun i => (χ _).isLt, fun i j hij => ?_, fun j hj => by simp⟩
      have hchi : χ (vertOfFirstIdx G (hfirst i.1 (hi' i))) =
          χ (vertOfFirstIdx G (hfirst j.1 (hi' j))) := Fin.ext hij
      have hmem_i : vertOfFirstIdx G (hfirst i.1 (hi' i)) ∈ (ψ R₀).1 := by
        rw [hbag, mem_cliqueCodeSet_iff]
        exact ⟨i.1, hi' i, (firstVertOf_vertOfFirstIdx G _).symm⟩
      have hmem_j : vertOfFirstIdx G (hfirst j.1 (hi' j)) ∈ (ψ R₀).1 := by
        rw [hbag, mem_cliqueCodeSet_iff]
        exact ⟨j.1, hi' j, (firstVertOf_vertOfFirstIdx G _).symm⟩
      have hv_eq := coloring_injOn_of_isClique χ (ψ R₀).2.1 hmem_i hmem_j hchi
      have hidx := congrArg (firstVertOf G) hv_eq
      rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at hidx
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Nat.ne_of_lt (hmono i.1 j.1 hlt (hi' j)) hidx
      · exact Nat.ne_of_gt (hmono j.1 i.1 hgt (hi' i)) hidx
    · have hm : m = k := by simp [m, hev]
      have hkR : (ψ R₀).1.ncard = k := by
        rw [hbag, cliqueCodeSet_ncard hvalid, hm]
      let mc := missingColor χ (ψ R₀).2.1 (ψ R₀).2.2.1 hkR
      have hi' : ∀ i : ℕ, i < k → i < m := fun i hi => by dsimp only [m]; simp [hev, hi]
      let f : Fin (k + 1) → ℕ := fun i =>
        if hi : i.1 < k then (χ (vertOfFirstIdx G (hfirst i.1 (hi' i.1 hi)))).val
        else mc.val
      refine ⟨f, fun i => by
          dsimp only [f]
          split_ifs
          · exact (χ _).isLt
          · exact mc.isLt,
        fun i j hij => ?_, fun j hj => by
          have hj' : j < k := by dsimp only [m] at hj; simp only [hev, ↓reduceIte] at hj; exact hj
          simp only [f, hj', ↓reduceDIte]⟩
      dsimp only [f] at hij
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hchi : χ (vertOfFirstIdx G (hfirst i.1 (hi' i.1 hi))) =
            χ (vertOfFirstIdx G (hfirst j.1 (hi' j.1 hj))) := Fin.ext hij
        have hmem_i : vertOfFirstIdx G (hfirst i.1 (hi' i.1 hi)) ∈ (ψ R₀).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨i.1, hi' i.1 hi, (firstVertOf_vertOfFirstIdx G _).symm⟩
        have hmem_j : vertOfFirstIdx G (hfirst j.1 (hi' j.1 hj)) ∈ (ψ R₀).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨j.1, hi' j.1 hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
        have hv_eq := coloring_injOn_of_isClique χ (ψ R₀).2.1 hmem_i hmem_j hchi
        have hidx := congrArg (firstVertOf G) hv_eq
        rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at hidx
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Nat.ne_of_lt (hmono i.1 j.1 hlt (hi' j.1 hj)) hidx
        · exact Nat.ne_of_gt (hmono j.1 i.1 hgt (hi' i.1 hi)) hidx
      · simp only [hi, hj, ↓reduceDIte] at hij
        exfalso
        have hmem_i : vertOfFirstIdx G (hfirst i.1 (hi' i.1 hi)) ∈ (ψ R₀).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨i.1, hi' i.1 hi, (firstVertOf_vertOfFirstIdx G _).symm⟩
        exact missingColor_notMem χ (ψ R₀).2.1 (ψ R₀).2.2.1 hkR _ hmem_i (Fin.ext hij)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exfalso
        have hmem_j : vertOfFirstIdx G (hfirst j.1 (hi' j.1 hj)) ∈ (ψ R₀).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨j.1, hi' j.1 hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
        exact missingColor_notMem χ (ψ R₀).2.1 (ψ R₀).2.2.1 hkR _ hmem_j (Fin.ext hij.symm)
      · exact Fin.ext (by omega)
  obtain ⟨f, hflt, hfinj, hfeq⟩ := hcol_vec
  refine ⟨encodeTuple (k + 1) (k + 1) f, ?_, ?_⟩
  · rw [isPermCode_iff]
    refine ⟨encodeTuple_lt f hflt, fun i j hi hj hij => ?_⟩
    rw [show permDigit (k + 1) (encodeTuple (k + 1) (k + 1) f) i = f ⟨i, hi⟩ from
        tupleDigit_encodeTuple f hflt ⟨i, hi⟩,
      show permDigit (k + 1) (encodeTuple (k + 1) (k + 1) f) j = f ⟨j, hj⟩ from
        tupleDigit_encodeTuple f hflt ⟨j, hj⟩]
    exact fun h => hij (congrArg Fin.val (hfinj h))
  · dsimp only
    intro v hv
    change v ∈ (ψ R₀).1 at hv
    rw [hbag, mem_cliqueCodeSet_iff] at hv
    obtain ⟨j, hj, hdj⟩ := hv
    rw [← hdj, tupleDigitPos_spec hmono hj]
    have hjlt : j < k + 1 := by dsimp only [m] at hj; split_ifs at hj <;> omega
    rw [show permDigit (k + 1) (encodeTuple (k + 1) (k + 1) f) j = f ⟨j, hjlt⟩ from
        tupleDigit_encodeTuple f hflt ⟨j, hjlt⟩, hfeq j hj]
    congr 2
    apply firstVertOf_injective G
    rw [firstVertOf_vertOfFirstIdx, hdj]

/-! ### Part 3: Lemma 10 — Upward Colour Trace and Exact Node Labels -/

private theorem kTreeColorTrace_spec {k : ℕ} {G : Graph}
    (hG : G.induced.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices})
    (R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices})
    (χ : G.induced.Coloring (Fin (k + 1))) :
    let 𝒯 := kTreeCliqueTreeGraph k G
    let ψ := kTreeCliqueTreeGraphIso k G
    let r₀ := firstVertOf 𝒯 R₀
    ∀ d rem (x : {x // x ∈ 𝒯.vertices}) (v : {v // v ∈ G.vertices}),
      𝒯.induced.dist R₀ x = d → d ≤ rem → v ∈ (ψ x).1 →
      let res := kTreeColorTrace k G 𝒯 r₀ rem (firstVertOf 𝒯 x, firstVertOf G v)
      (res.1 = r₀ ∧ ∃ w ∈ (ψ R₀).1, res.2 = firstVertOf G w ∧ χ w = χ v) ∨
      (res.1 ≠ r₀ ∧ ∃ hkR : (ψ R₀).1.ncard = k,
        χ v = missingColor χ (ψ R₀).2.1 (ψ R₀).2.2.1 hkR) := by
  intro 𝒯 ψ r₀ d
  have hT : 𝒯.induced.IsTree := ψ.isTree_iff.mpr (kTreeCliqueTree_isTree hG hcard)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro rem x v hd hrem hvx
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hxR : x = R₀ := (hT.connected.dist_eq_zero_iff.mp hd).symm
      subst hxR
      left
      cases rem with
      | zero => exact ⟨rfl, v, hvx, rfl, rfl⟩
      | succ rem' =>
        rw [kTreeColorTrace_succ, kTreeColorStep_eq]
        simp only [r₀, or_true, ↓reduceIte]
        exact ⟨trivial, v, hvx, rfl, rfl⟩
    · obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hx_ne : x ≠ R₀ := fun heq => by subst heq; simp at hd; omega
      have hx_ne_idx : firstVertOf 𝒯 x ≠ r₀ := (firstVertOf_injective 𝒯).ne hx_ne
      let p := hT.treeParent R₀ x
      have hch_p : hT.IsChild R₀ p x := hT.isChild_treeParent hx_ne
      have hp_idx : treeParentIdx 𝒯 r₀ (firstVertOf 𝒯 x) = firstVertOf 𝒯 p :=
        treeParentIdx_spec hT R₀ x hx_ne
      have hdp : 𝒯.induced.dist R₀ p = d - 1 := by
        have := (hT.isChild_iff_adj_and_dist_eq.mp hch_p).2; omega
      by_cases hvp : v ∈ (ψ p).1
      · have hcont : kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 p) (firstVertOf G v) = true :=
          (kTreeNodeContains_iff k G p v).mpr hvp
        have hstep : kTreeColorStep k G 𝒯 r₀ (rem' + 1, (firstVertOf 𝒯 x, firstVertOf G v)) =
            some (rem', (firstVertOf 𝒯 p, firstVertOf G v)) := by
          rw [kTreeColorStep_eq]
          simp [hx_ne_idx, hp_idx, hcont]
        have htr : kTreeColorTrace k G 𝒯 r₀ (rem' + 1) (firstVertOf 𝒯 x, firstVertOf G v) =
            kTreeColorTrace k G 𝒯 r₀ rem' (firstVertOf 𝒯 p, firstVertOf G v) := by
          change (match kTreeColorStep k G 𝒯 r₀ (rem' + 1, (firstVertOf 𝒯 x, firstVertOf G v)) with
            | none => _ | some (_, st') => kTreeColorTrace k G 𝒯 r₀ rem' st') = _
          rw [hstep]
        dsimp only
        rw [htr]
        exact ih (d - 1) (by omega) rem' p v hdp (by omega) hvp
      · have hcont : kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 p) (firstVertOf G v) = false :=
          Bool.eq_false_iff.mpr fun ht => hvp ((kTreeNodeContains_iff k G p v).mp ht)
        -- Since `v ∈ (ψ x).1 \ (ψ p).1` and `ψ p ~ ψ x`, `ψ p` is a `k`-clique inside `ψ x`!
        have hadj_px : (kTreeCliqueTree G.induced k).Adj (ψ p) (ψ x) := ψ.map_rel_iff.mpr hch_p.adj
        have hpx_info : (ψ p).1.ncard = k ∧ (ψ x).1.ncard = k + 1 ∧ (ψ p).1 ⊆ (ψ x).1 := by
          rcases hadj_px with ⟨h1, h2, hsub⟩ | ⟨_, _, hsub⟩
          · exact ⟨h1, h2, hsub⟩
          · exact absurd (hsub hvx) hvp
        have hχv_miss : χ v = missingColor χ (ψ p).2.1 (ψ p).2.2.1 hpx_info.1 := by
          rw [missingColor_eq_iff]
          intro u hu
          have huv : v ≠ u := fun h => hvp (h ▸ hu)
          exact χ.valid ((ψ x).2.1 hvx (hpx_info.2.2 hu) huv).symm
        by_cases hpR : p = R₀
        · have hstep : kTreeColorStep k G 𝒯 r₀ (rem' + 1, (firstVertOf 𝒯 x, firstVertOf G v)) =
              none := by
            rw [kTreeColorStep_eq]
            rw [hpR] at hp_idx hcont
            simp [hx_ne_idx, hp_idx, r₀, hcont]
          right
          rw [kTreeColorTrace_succ, hstep]
          refine ⟨hx_ne_idx, hpR ▸ hpx_info.1, ?_⟩
          have hgen : ∀ (q₁ q₂ : {x // x ∈ 𝒯.vertices}) (hq : q₁ = q₂)
              (h1 : (ψ q₁).1.ncard = k) (h2 : (ψ q₂).1.ncard = k),
              missingColor χ (ψ q₁).2.1 (ψ q₁).2.2.1 h1 =
                missingColor χ (ψ q₂).2.1 (ψ q₂).2.2.1 h2 := by
            rintro q _ rfl _ _; rfl
          exact hχv_miss.trans (hgen p R₀ hpR hpx_info.1 (hpR ▸ hpx_info.1))
        · have hp_ne_idx : firstVertOf 𝒯 p ≠ r₀ := (firstVertOf_injective 𝒯).ne hpR
          let gp := hT.treeParent R₀ p
          have hch_gp : hT.IsChild R₀ gp p := hT.isChild_treeParent hpR
          have hgp_idx : treeParentIdx 𝒯 r₀ (firstVertOf 𝒯 p) = firstVertOf 𝒯 gp :=
            treeParentIdx_spec hT R₀ p hpR
          have hdgp : 𝒯.induced.dist R₀ gp = d - 2 := by
            have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hch_gp).2; omega
          have hadj_gpp : (kTreeCliqueTree G.induced k).Adj (ψ gp) (ψ p) :=
            ψ.map_rel_iff.mpr hch_gp.adj
          have hgpp_info : (ψ gp).1.ncard = k + 1 ∧ (ψ p).1 ⊆ (ψ gp).1 := by
            rcases hadj_gpp with ⟨h1, h2, _⟩ | ⟨_, h2, hsub⟩
            · omega
            · exact ⟨h2, hsub⟩
          -- Unique vertex `w ∈ (ψ gp).1 \ (ψ p).1`!
          have hdiff1 : ((ψ gp).1 \ (ψ p).1).ncard = 1 := by
            have := Set.ncard_sdiff_add_ncard_of_subset hgpp_info.2 (ψ gp).2.2.1
            omega
          obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff1
          have hw_mem : w ∈ (ψ gp).1 ∧ w ∉ (ψ p).1 := by
            have : w ∈ (ψ gp).1 \ (ψ p).1 := by rw [hw_eq]; exact Set.mem_singleton w
            exact this
          have hχw_miss : χ w = missingColor χ (ψ p).2.1 (ψ p).2.2.1 hpx_info.1 := by
            rw [missingColor_eq_iff]
            intro u hu
            have hwu : w ≠ u := fun h => hw_mem.2 (h ▸ hu)
            exact χ.valid ((ψ gp).2.1 hw_mem.1 (hgpp_info.2 hu) hwu).symm
          have hχ_eq : χ w = χ v := hχw_miss.trans hχv_miss.symm
          -- Show `tupleUniqueDiff` computes `firstVertOf G w`!
          have hgp_even : gp.1 % 2 = 0 :=
            (kTreeCliqueTreeGraphIso_even_iff k G gp).mpr hgpp_info.1
          have hp_odd : p.1 % 2 ≠ 0 := fun hev => by
            have h1 : (ψ p).1.ncard = k + 1 := (kTreeCliqueTreeGraphIso_even_iff k G p).mp hev
            have h2 := hpx_info.1
            omega
          have hgp_valid : isValidCliqueCode (k + 1) G (gp.1 / 2) = true :=
            (kTreeCliqueTreeGraph_validCode k G gp).1 hgp_even
          have hgp_bag : (ψ gp).1 = cliqueCodeSet (k + 1) G (gp.1 / 2) := by
            dsimp only [ψ]; rw [kTreeCliqueTreeGraphIso_bag_eq]; simp [hgp_even]
          have hp_bag : (ψ p).1 = cliqueCodeSet k G (p.1 / 2) := by
            dsimp only [ψ]; rw [kTreeCliqueTreeGraphIso_bag_eq]; simp [hp_odd]
          have hw_diff : tupleUniqueDiff (k + 1) k G.vertices.length (gp.1 / 2) (p.1 / 2) =
              firstVertOf G w := by
            refine tupleUniqueDiff_spec ?_ ?_ ?_
            · have hmem := hw_mem.1; rw [hgp_bag, mem_cliqueCodeSet_iff] at hmem; exact hmem
            · exact Bool.eq_false_iff.mpr fun ht => hw_mem.2 (hp_bag.symm ▸ ht)
            · intro j hj hfalse
              obtain ⟨_, hfirst_gp, _, _⟩ := isValidCliqueCode_spec hgp_valid
              let u : {x // x ∈ G.vertices} := vertOfFirstIdx G (hfirst_gp j hj)
              have hu_gp : u ∈ (ψ gp).1 := by
                rw [hgp_bag, mem_cliqueCodeSet_iff]
                exact ⟨j, hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
              have hu_notp : u ∉ (ψ p).1 := fun ht => by
                rw [hp_bag, mem_cliqueCodeSet_iff, firstVertOf_vertOfFirstIdx] at ht
                rw [tupleContains_iff.mpr ht] at hfalse; cases hfalse
              have hu_w : u = w := by
                have : u ∈ (ψ gp).1 \ (ψ p).1 := ⟨hu_gp, hu_notp⟩
                rw [hw_eq] at this; exact this
              rw [← firstVertOf_vertOfFirstIdx G (hfirst_gp j hj)]
              exact congrArg (firstVertOf G) hu_w
          have hstep : kTreeColorStep k G 𝒯 r₀ (rem' + 1, (firstVertOf 𝒯 x, firstVertOf G v)) =
              some (rem', (firstVertOf 𝒯 gp, firstVertOf G w)) := by
            rw [kTreeColorStep_eq]
            dsimp only
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, hx_ne_idx, or_self, ↓reduceIte,
              hp_idx, hcont, Bool.false_eq_true, hp_ne_idx, hgp_idx, Nat.add_sub_cancel]
            dsimp only [𝒯]
            rw [kTreeCliqueTreeGraph_getD_firstVertOf, kTreeCliqueTreeGraph_getD_firstVertOf,
              hw_diff]
          have hrec := ih (d - 2) (by omega) rem' gp w hdgp (by omega) hw_mem.1
          have htr : kTreeColorTrace k G 𝒯 r₀ (rem' + 1) (firstVertOf 𝒯 x, firstVertOf G v) =
              kTreeColorTrace k G 𝒯 r₀ rem' (firstVertOf 𝒯 gp, firstVertOf G w) := by
            change (match kTreeColorStep k G 𝒯 r₀
                (rem' + 1, (firstVertOf 𝒯 x, firstVertOf G v)) with
              | none => _ | some (_, st') => kTreeColorTrace k G 𝒯 r₀ rem' st') = _
            rw [hstep]
          dsimp only
          rw [htr, ← hχ_eq]
          exact hrec

/-- **Lemma 10 (correctness of `kTreeVertColor`, `main.tex:636-653`)**: for every `k`-tree `G` with
`k + 1 ≤ Nat.card V`, every valid permutation code `permCode`, and the unique proper
`(k + 1)`-colouring `χ` extending `permCode` on the centre `R₀`, `kTreeVertColor` evaluates
`(χ v).val` on every `(x, v)` with `v ∈ bag(x)`. -/
theorem kTreeVertColor_eq_chi {k : ℕ} {G : Graph}
    (hG : G.induced.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices})
    (R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices})
    {permCode : ℕ} (hp : isPermCode (k + 1) permCode = true)
    (χ : G.induced.Coloring (Fin (k + 1)))
    (hχ : ∀ v ∈ (kTreeCliqueTreeGraphIso k G R₀).1,
      (χ v).val = permDigit (k + 1) permCode
        (tupleDigitPos (if R₀.1 % 2 = 0 then k + 1 else k) G.vertices.length (R₀.1 / 2)
          (firstVertOf G v)))
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices})
    {v : {v // v ∈ G.vertices}} (hvx : v ∈ (kTreeCliqueTreeGraphIso k G x).1) :
    kTreeVertColor k G (kTreeCliqueTreeGraph k G) (firstVertOf (kTreeCliqueTreeGraph k G) R₀)
      permCode (firstVertOf (kTreeCliqueTreeGraph k G) x) (firstVertOf G v) = (χ v).val := by
  let 𝒯 := kTreeCliqueTreeGraph k G
  let ψ := kTreeCliqueTreeGraphIso k G
  have hT : 𝒯.induced.IsTree := ψ.isTree_iff.mpr (kTreeCliqueTree_isTree hG hcard)
  have hdist_le : 𝒯.induced.dist R₀ x ≤ 𝒯.vertices.length := by
    have h1 : (hT.uniquePath R₀ x).length + 1 = (hT.uniquePath R₀ x).support.length := by
      simp
    have hnd : (hT.uniquePath R₀ x).support.Nodup := (hT.uniquePath_isPath R₀ x).support_nodup
    have hcard_le : (hT.uniquePath R₀ x).support.length ≤ Nat.card {y // y ∈ 𝒯.vertices} := by
      classical
      rw [← List.toFinset_card_of_nodup hnd, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    rw [← numFirstVerts_eq_card 𝒯] at hcard_le
    have hle := numFirstVerts_le_length 𝒯
    rw [hT.uniquePath_length_eq_dist] at h1
    omega
  have htrace := kTreeColorTrace_spec hG hcard R₀ χ (𝒯.induced.dist R₀ x) 𝒯.vertices.length x v
    rfl hdist_le hvx
  rw [kTreeVertColor_eq]
  dsimp only [𝒯, ψ] at htrace ⊢
  rcases htrace with ⟨h1, w, hwR, h2, hχw⟩ | ⟨h1, hkR, hχmiss⟩
  · simp only [h1, ↓reduceIte, h2, kTreeCliqueTreeGraph_getD_firstVertOf]
    have hm_lt : (if R₀.1 % 2 = 0 then
        tupleDigitPos (k + 1) G.vertices.length (R₀.1 / 2) (firstVertOf G w)
      else tupleDigitPos k G.vertices.length (R₀.1 / 2) (firstVertOf G w)) < k + 1 := by
      by_cases hev : R₀.1 % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hvalid := (kTreeCliqueTreeGraph_validCode k G R₀).1 hev
        have hw' : w ∈ cliqueCodeSet (k + 1) G (R₀.1 / 2) := by
          rw [kTreeCliqueTreeGraphIso_bag_eq] at hwR; simpa [hev] using hwR
        obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp hw'
        rw [← hdj, tupleDigitPos_spec (isValidCliqueCode_spec hvalid).2.2.1 hj]; exact hj
      · simp only [hev, ↓reduceIte]
        have hvalid := (kTreeCliqueTreeGraph_validCode k G R₀).2 hev
        have hw' : w ∈ cliqueCodeSet k G (R₀.1 / 2) := by
          rw [kTreeCliqueTreeGraphIso_bag_eq] at hwR; simpa [hev] using hwR
        obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp hw'
        rw [← hdj, tupleDigitPos_spec (isValidCliqueCode_spec hvalid).2.2.1 hj]; omega
    simp only [hm_lt, ↓reduceIte, ← hχw]
    rw [hχ w hwR]
    by_cases hev : R₀.1 % 2 = 0 <;> simp [hev]
  · simp only [h1, ↓reduceIte]
    have hodd : R₀.1 % 2 ≠ 0 := fun hev => by
      have := (kTreeCliqueTreeGraphIso_even_iff k G R₀).mp hev; omega
    have hvalid := (kTreeCliqueTreeGraph_validCode k G R₀).2 hodd
    obtain ⟨_, _, hmono, _⟩ := isValidCliqueCode_spec hvalid
    obtain ⟨_, hdist⟩ := isPermCode_iff.mp hp
    have hbag : (kTreeCliqueTreeGraphIso k G R₀).1 = cliqueCodeSet k G (R₀.1 / 2) := by
      rw [kTreeCliqueTreeGraphIso_bag_eq]; simp [hodd]
    have hmiss_eq : missingColor χ (kTreeCliqueTreeGraphIso k G R₀).2.1
          (kTreeCliqueTreeGraphIso k G R₀).2.2.1 hkR =
        ⟨permDigit (k + 1) permCode k, Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
      symm
      rw [missingColor_eq_iff]
      intro u hu heq
      have hval := congrArg Fin.val heq
      rw [hχ u hu] at hval
      simp only [hodd, ↓reduceIte] at hval
      rw [hbag, mem_cliqueCodeSet_iff] at hu
      obtain ⟨j, hj, hdj⟩ := hu
      rw [← hdj, tupleDigitPos_spec hmono hj] at hval
      exact hdist j k (by omega) (Nat.lt_succ_self k) (by omega) hval
    rw [hχmiss, hmiss_eq]

/-- **Lemma 10 (exact node labels)**: `colorOf` on `kTreeColorList k G permCode` equals
`kTreeNodeLabel χ (kTreeCliqueTreeGraphIso k G x)` at every node `x` of `𝒯`. -/
theorem colorOf_kTreeColorList_eq {k : ℕ} {G : Graph}
    (hG : G.induced.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices})
    {R₀ : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}}
    (hR₀ : ∀ u, IsGraphCenter (kTreeCliqueTreeGraph k G).induced u ↔ u = R₀)
    {permCode : ℕ} (hp : isPermCode (k + 1) permCode = true)
    (χ : G.induced.Coloring (Fin (k + 1)))
    (hχ : ∀ v ∈ (kTreeCliqueTreeGraphIso k G R₀).1,
      (χ v).val = permDigit (k + 1) permCode
        (tupleDigitPos (if R₀.1 % 2 = 0 then k + 1 else k) G.vertices.length (R₀.1 / 2)
          (firstVertOf G v)))
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) :
    colorOf (kTreeCliqueTreeGraph k G) (kTreeColorList k G permCode) x.1 =
      kTreeNodeLabel χ (kTreeCliqueTreeGraphIso k G x) := by
  let 𝒯 := kTreeCliqueTreeGraph k G
  let ψ := kTreeCliqueTreeGraphIso k G
  have hT : 𝒯.induced.IsTree := ψ.isTree_iff.mpr (kTreeCliqueTree_isTree hG hcard)
  have hcen : treeCenterIdx 𝒯 = firstVertOf 𝒯 R₀ := treeCenterIdx_spec hT hR₀
  have hcol_eq : colorOf 𝒯 (kTreeColorList k G permCode) x.1 =
      kTreeNodeLabelAt k G 𝒯 (firstVertOf 𝒯 R₀) permCode (firstVertOf 𝒯 x) := by
    unfold colorOf
    rw [kTreeColorList_eq]
    dsimp only [𝒯] at hcen ⊢
    rw [hcen, show (kTreeCliqueTreeGraph k G).vertices.idxOf x.1 =
      firstVertOf (kTreeCliqueTreeGraph k G) x from rfl]
    change ((List.map (kTreeNodeLabelAt k G (kTreeCliqueTreeGraph k G)
      (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode)
      (List.range (kTreeCliqueTreeGraph k G).vertices.length))[
        firstVertOf (kTreeCliqueTreeGraph k G) x]?).getD 0 = _
    rw [List.getElem?_eq_getElem (by simp [firstVertOf_lt _ x]), Option.getD_some]
    simp
  rw [hcol_eq, kTreeNodeLabelAt_eq, kTreeNodeLabel_eq]
  dsimp only [𝒯, ψ]
  rw [kTreeCliqueTreeGraph_getD_firstVertOf]
  by_cases hev : x.1 % 2 = 0
  · have hk1 : (kTreeCliqueTreeGraphIso k G x).1.ncard = k + 1 :=
      (kTreeCliqueTreeGraphIso_even_iff k G x).mp hev
    simp [hev, show (kTreeCliqueTreeGraphIso k G x).1.ncard ≠ k by omega]
  · have hvalid := (kTreeCliqueTreeGraph_validCode k G x).2 hev
    have hbag : (kTreeCliqueTreeGraphIso k G x).1 = cliqueCodeSet k G (x.1 / 2) := by
      rw [kTreeCliqueTreeGraphIso_bag_eq]; simp [hev]
    have hkx : (kTreeCliqueTreeGraphIso k G x).1.ncard = k := by
      rw [hbag, cliqueCodeSet_ncard hvalid]
    simp only [hev, ↓reduceIte, hkx, ↓reduceDIte]
    obtain ⟨_, hfirst, _, _⟩ := isValidCliqueCode_spec hvalid
    have huses_iff : ∀ m (hm : m ≤ k) (c : ℕ),
        kTreeCliqueUsesColor m k G (kTreeCliqueTreeGraph k G)
          (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
          (firstVertOf (kTreeCliqueTreeGraph k G) x) c = true ↔
          ∃ j, ∃ hj : j < m,
            (χ (vertOfFirstIdx G (hfirst j (lt_of_lt_of_le hj hm)))).val = c := by
      intro m
      induction m with
      | zero => intro _ c; simp [kTreeCliqueUsesColor_zero]
      | succ m ih =>
        intro hm c
        rw [kTreeCliqueUsesColor_succ]
        dsimp only
        simp only [kTreeCliqueTreeGraph_getD_firstVertOf, Bool.or_eq_true, decide_eq_true_eq,
          ih (by omega)]
        have hv_mem : vertOfFirstIdx G (hfirst m hm) ∈ (kTreeCliqueTreeGraphIso k G x).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨m, hm, (firstVertOf_vertOfFirstIdx G _).symm⟩
        have hvc : kTreeVertColor k G (kTreeCliqueTreeGraph k G)
            (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
            (firstVertOf (kTreeCliqueTreeGraph k G) x)
            (tupleDigit G.vertices.length (x.1 / 2) m) =
            (χ (vertOfFirstIdx G (hfirst m hm))).val := by
          simpa only [firstVertOf_vertOfFirstIdx G (hfirst m hm)] using
            kTreeVertColor_eq_chi hG hcard R₀ hp χ hχ x hv_mem
        rw [hvc]
        constructor
        · rintro (⟨j, hj, hcj⟩ | hcm)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hcj⟩
          · exact ⟨m, Nat.lt_succ_self m, hcm⟩
        · rintro ⟨j, hj, hcj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, hcj⟩
          · exact Or.inr hcj
    have huses_k : ∀ c : Fin (k + 1),
        kTreeCliqueUsesColor k k G (kTreeCliqueTreeGraph k G)
          (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
          (firstVertOf (kTreeCliqueTreeGraph k G) x) c.val = false ↔
          c = missingColor χ (kTreeCliqueTreeGraphIso k G x).2.1
            (kTreeCliqueTreeGraphIso k G x).2.2.1 hkx := by
      intro c
      rw [Bool.eq_false_iff, ne_eq, huses_iff k le_rfl c.val, missingColor_eq_iff]
      constructor
      · intro hno v hv hvc
        rw [hbag, mem_cliqueCodeSet_iff] at hv
        obtain ⟨j, hj, hdj⟩ := hv
        refine hno ⟨j, hj, ?_⟩
        have hveq : vertOfFirstIdx G (hfirst j hj) = v :=
          firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx, hdj])
        rw [hveq, hvc]
      · rintro hall ⟨j, hj, hcj⟩
        have hv_mem : vertOfFirstIdx G (hfirst j hj) ∈ (kTreeCliqueTreeGraphIso k G x).1 := by
          rw [hbag, mem_cliqueCodeSet_iff]
          exact ⟨j, hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
        exact hall _ hv_mem (Fin.ext hcj)
    set mc := missingColor χ (kTreeCliqueTreeGraphIso k G x).2.1
      (kTreeCliqueTreeGraphIso k G x).2.2.1 hkx
    have hsearch_eq : ∀ b ≤ k + 1, mc.val < b →
        kTreeMissingColorSearch b k G (kTreeCliqueTreeGraph k G)
          (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
          (firstVertOf (kTreeCliqueTreeGraph k G) x) = mc.val := by
      intro b
      induction b with
      | zero => intro _ hlt; omega
      | succ c ih =>
        intro hc hmc
        rw [kTreeMissingColorSearch_succ]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmc with hlt | heq
        · have hne : (⟨c, hc⟩ : Fin (k + 1)) ≠ mc := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have htrue : kTreeCliqueUsesColor k k G (kTreeCliqueTreeGraph k G)
              (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
              (firstVertOf (kTreeCliqueTreeGraph k G) x) c = true := by
            cases h : kTreeCliqueUsesColor k k G (kTreeCliqueTreeGraph k G)
                (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
                (firstVertOf (kTreeCliqueTreeGraph k G) x) c
            · exact absurd ((huses_k ⟨c, hc⟩).mp h) hne
            · rfl
          simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega) hlt
        · have hfalse : kTreeCliqueUsesColor k k G (kTreeCliqueTreeGraph k G)
              (firstVertOf (kTreeCliqueTreeGraph k G) R₀) permCode
              (firstVertOf (kTreeCliqueTreeGraph k G) x) c = false :=
            (huses_k ⟨c, hc⟩).mpr (Fin.ext heq.symm)
          simp only [hfalse, Bool.not_false, ↓reduceIte]
          exact heq.symm
    exact hsearch_eq (k + 1) le_rfl mc.isLt

end Papers.arxiv_2408_10338
