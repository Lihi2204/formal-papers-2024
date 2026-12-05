module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2407_00237.SeparatorProfileStep

import Papers.arxiv_2407_00237.MSOCharacterization
import Papers.arxiv_2407_00237.SeparatorProfileSound
import Mathlib.Data.Finset.Card

/-!
# Section 3.2 (Part 1e): Root Completeness and Exact `3-DPTP` Decision Characterization

Proves `decideThreeDPTP_complete` and `decideThreeDPTP_eq_true_iff` for all digraphs whose
underlying undirected graph has treewidth at most `w : ℕ`.

## Main results

* `Papers.arxiv_2407_00237.decideThreeDPTP_complete`
* `Papers.arxiv_2407_00237.decideThreeDPTP_eq_true_iff`
-/

public section

namespace Papers.arxiv_2407_00237

section SeparatorProfileComplete


/-- **Completeness of `decideThreeDPTP` on bounded-treewidth digraphs**: if
`underlyingGraph (digraphOfBits n adj)` has treewidth at most `w` and `HasThreeDPTP` holds, then
`decideThreeDPTP w n adj v₁ v₂ v₃ v₄ p = true`. -/
theorem decideThreeDPTP_complete {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ} {p : Bool}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (htw : (underlyingGraph (digraphOfBits n adj)).HasTreewidthLe w)
    (hsol : HasThreeDPTP (digraphOfBits n adj) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ ⟨v₄, hv₄⟩
      (if p then 1 else 0)) :
    decideThreeDPTP w n adj v₁ v₂ v₃ v₄ p = true := by
  classical
  have hn : 0 < n := by omega
  let G := digraphOfBits n adj
  obtain ⟨P, pre, mid, suf, hP, hPpar, hPeq⟩ :=
    (hasThreeDPTP_iff_ordered_dipath G ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ ⟨v₄, hv₄⟩
      (if p then 1 else 0)).mp hsol
  -- Distinctness `v₂ ≠ v₃` and `v₁ ≠ v₄` from `P.Nodup` and `P = pre ++ v₂ :: mid ++ v₃ :: suf`.
  have hv23 : v₂ ≠ v₃ := by
    intro h
    obtain ⟨P₁, _, P₃, h1, _, h3, _, _, h13, _⟩ := hsol
    have hfin : (⟨v₂, hv₂⟩ : Fin n) = ⟨v₃, hv₃⟩ := Fin.ext h
    exact h13 ⟨v₂, hv₂⟩ (isDipath_end_mem h1) (hfin ▸ isDipath_start_mem h3)
  have hv14 : (⟨v₁, hv₁⟩ : Fin n) ≠ ⟨v₄, hv₄⟩ := by
    intro h
    have hlen : 2 ≤ P.length := by rw [hPeq]; simp; omega
    rcases hPc : P with _ | ⟨a, rest⟩
    · rw [hPc] at hlen; simp at hlen
    have ha : a = ⟨v₁, hv₁⟩ := Option.some.inj (by simpa [hPc] using hP.2.1)
    subst ha
    rcases rest with _ | ⟨b, bs⟩
    · rw [hPc] at hlen; simp at hlen
    have hmem : (⟨v₄, hv₄⟩ : Fin n) ∈ b :: bs :=
      List.mem_of_getLast? (by simpa [hPc] using hP.2.2.1)
    exact (List.nodup_cons.mp (hPc ▸ hP.1)).1 (h ▸ hmem)
  -- Unpack the width-`≤ w` tree decomposition `(T, X)` and construct `bagCode : Fin m → ℕ`.
  obtain ⟨m, T, X, hTD, hbags⟩ := htw
  have hbag_ex : ∀ t : Fin m, ∃ code < n ^ (w + 1),
      ∀ u : Fin n, u ∈ sepFinset w n v₁ v₂ v₃ v₄ code ↔
        u ∈ X t ∨ u ∈ ({⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩} : Finset (Fin n)) := by
    intro t
    let B : Finset (Fin n) := Finset.univ.filter fun u ↦ u ∈ X t
    have hB_coe : (B : Set (Fin n)) = X t := by ext u; simp [B]
    have hcard : B.card ≤ w + 1 := by
      have := (hbags t).2
      rw [← hB_coe, Set.ncard_coe_finset] at this
      exact this
    obtain ⟨code, hlt, heq⟩ := exists_code_sepFinset_eq hv₁ hv₂ hv₃ hv₄ B hcard
    refine ⟨code, hlt, fun u ↦ ?_⟩
    rw [heq, Finset.mem_union]
    simp [B]
  let bagCode (t : Fin m) : ℕ := (hbag_ex t).choose
  have hbag_lt : ∀ t : Fin m, bagCode t < n ^ (w + 1) := fun t ↦ (hbag_ex t).choose_spec.1
  have hbag_eq : ∀ (t : Fin m) (u : Fin n),
      u ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t) ↔
        u ∈ X t ∨ u ∈ ({⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩} : Finset (Fin n)) :=
    fun t ↦ (hbag_ex t).choose_spec.2
  -- Pick any root bag `t₀ : Fin m` (exists because bags cover `⟨v₁, hv₁⟩`).
  obtain ⟨t₀, _⟩ := hTD.exists_mem_of_vertex ⟨v₁, hv₁⟩
  let code₀ := bagCode t₀
  let S₀ := sepFinset w n v₁ v₂ v₃ v₄ code₀
  have hv1S : (⟨v₁, hv₁⟩ : Fin n) ∈ S₀ := by
    simp only [S₀, mem_sepFinset_iff, inSep_eq_true_iff]
    exact ⟨0, by omega, rfl⟩
  have hv2S : (⟨v₂, hv₂⟩ : Fin n) ∈ S₀ := by
    simp only [S₀, mem_sepFinset_iff, inSep_eq_true_iff]
    exact ⟨1, by omega, rfl⟩
  have hv3S : (⟨v₃, hv₃⟩ : Fin n) ∈ S₀ := by
    simp only [S₀, mem_sepFinset_iff, inSep_eq_true_iff]
    exact ⟨2, by omega, rfl⟩
  have hv4S : (⟨v₄, hv₄⟩ : Fin n) ∈ S₀ := by
    simp only [S₀, mem_sepFinset_iff, inSep_eq_true_iff]
    exact ⟨3, by omega, rfl⟩
  -- Split `P` at `S₀` into minimal `S₀`-to-`S₀` segments `R 0, ..., R (k - 1)`.
  obtain ⟨k, u, R, hk1, hu0, huk, huS, hu_inj, hR, _, _, _, hRdisj, hRord, hRpar⟩ :=
    split_dipath_at_finset hP hv1S hv4S hv14
  have hv2P : (⟨v₂, hv₂⟩ : Fin n) ∈ P := by rw [hPeq]; simp
  have hv3P : (⟨v₃, hv₃⟩ : Fin n) ∈ P := by rw [hPeq]; simp
  obtain ⟨a, b, hab, hbk, hua, hub⟩ :=
    hRord ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ hv2P hv3P hv2S hv3S ⟨pre, mid, suf, hPeq⟩
  -- Canonical slot helpers on `code₀`.
  have hcan_eq_imp : ∀ {x y : Fin n}, x ∈ S₀ → y ∈ S₀ →
      canonSlot w n v₁ v₂ v₃ v₄ code₀ x.val = canonSlot w n v₁ v₂ v₃ v₄ code₀ y.val → x = y := by
    intro x y hx hy heq
    have hx' : inSep w n v₁ v₂ v₃ v₄ code₀ x.val = true := by simpa [S₀, mem_sepFinset_iff] using hx
    have hy' : inSep w n v₁ v₂ v₃ v₄ code₀ y.val = true := by simpa [S₀, mem_sepFinset_iff] using hy
    exact Fin.ext (by
      rw [← (canonSlot_spec_of_inSep hx').2.1, heq, (canonSlot_spec_of_inSep hy').2.1])
  let segDig (t : ℕ) : ℕ :=
    1 + 2 * canonSlot w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val +
      (decide (pathParity (R t) = 1)).toNat
  have hsegDig_spec : ∀ t < k,
      segDig t < valBase w ∧ segDig t ≠ 0 ∧
      (segDig t - 1) / 2 = canonSlot w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val ∧
      decide ((segDig t - 1) % 2 = 1) = decide (pathParity (R t) = 1) := by
    intro t ht
    have hin : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
      simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
    have hlt := (canonSlot_spec_of_inSep hin).1
    rw [valBase_eq]
    dsimp only [segDig]
    by_cases hpar : pathParity (R t) = 1
    · simp only [hpar, decide_true, Bool.toNat_true]
      exact ⟨by omega, by omega, by omega, decide_eq_true (by omega)⟩
    · simp only [hpar, decide_false, Bool.toNat_false]
      exact ⟨by omega, by omega, by omega, decide_eq_false (by omega)⟩
  let hasBase (s : ℕ) : Prop :=
    ∃ t < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s ∧ (R t).length ≤ 2
  let hasComp (r' s : ℕ) : Prop :=
    ∃ t < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s ∧ 2 < (R t).length ∧
      ∀ x ∈ R t, x ≠ u t → x ≠ u (t + 1) → x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code₀ r'
  let baseFn (s : ℕ) : ℕ := if h : hasBase s then segDig h.choose else 0
  let compFn (r' s : ℕ) : ℕ := if h : hasComp r' s then segDig h.choose else 0
  let pid₀ := packProfile w baseFn
  let pidComp (r' : ℕ) : ℕ := packProfile w (compFn r')
  have hbaseFn_lt : ∀ s < w + 5, baseFn s < valBase w := fun s _ ↦ by
    dsimp only [baseFn]; split_ifs with h
    · exact (hsegDig_spec h.choose h.choose_spec.1).1
    · exact valBase_pos w
  have hcompFn_lt : ∀ r' s, s < w + 5 → compFn r' s < valBase w := fun r' s _ ↦ by
    dsimp only [compFn]; split_ifs with h
    · exact (hsegDig_spec h.choose h.choose_spec.1).1
    · exact valBase_pos w
  have hpid0_lt : pid₀ < profileCard w := packProfile_lt w hbaseFn_lt
  have hpidC_lt : ∀ r', pidComp r' < profileCard w := fun r' ↦ packProfile_lt w (hcompFn_lt r')
  have hbase_at : ∀ {s t : ℕ} (ht : t < k),
      canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s → (R t).length ≤ 2 → baseFn s = segDig t := by
    intro s t ht hcs hlen
    have hex : hasBase s := ⟨t, ht, hcs, hlen⟩
    simp only [baseFn, hex, ↓reduceDIte]
    have hueq := hcan_eq_imp (huS hex.choose (by omega)) (huS t (by omega))
      (hex.choose_spec.2.1.trans hcs.symm)
    rw [hu_inj hex.choose t (by omega) (by omega) hueq]
  have hcomp_at : ∀ {r' s t : ℕ} (ht : t < k),
      canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s → 2 < (R t).length →
      (∀ x ∈ R t, x ≠ u t → x ≠ u (t + 1) → x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code₀ r') →
      compFn r' s = segDig t := by
    intro r' s t ht hcs hlen hintC
    have hex : hasComp r' s := ⟨t, ht, hcs, hlen, hintC⟩
    simp only [compFn, hex, ↓reduceDIte]
    have hueq := hcan_eq_imp (huS hex.choose (by omega)) (huS t (by omega))
      (hex.choose_spec.2.1.trans hcs.symm)
    rw [hu_inj hex.choose t (by omega) (by omega) hueq]
  -- `isBasePid ... code₀ pid₀ = true`
  have hbase_ok : isBasePid w n adj v₁ v₂ v₃ v₄ code₀ pid₀ = true := by
    rw [isBasePid_eq_true_iff, isValidPid_eq_true_iff]
    refine ⟨⟨hpid0_lt, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · rw [pSlotVal_packProfile w hbaseFn_lt hs]
      by_cases hex : hasBase s
      · right
        obtain ⟨t, ht, hcs, hlen⟩ := hex
        rw [hbase_at ht hcs hlen]
        have hin0 : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
          simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
        have hin1 : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
          simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
        obtain ⟨_, _, hc0⟩ := canonSlot_spec_of_inSep hin0
        obtain ⟨hlt1, _, hc1⟩ := canonSlot_spec_of_inSep hin1
        obtain ⟨_, _, hdiv, _⟩ := hsegDig_spec t ht
        refine ⟨hcs ▸ hc0, hdiv ▸ hlt1, hdiv ▸ hc1, ?_, fun s2 hs2 ↦ ?_⟩
        · intro heq; rw [hdiv] at heq
          have := hu_inj t (t + 1) (by omega) (by omega)
            (hcan_eq_imp (huS t (by omega)) (huS (t + 1) (by omega)) (hcs.trans heq))
          omega
        · by_cases hs12 : s2 = s
          · exact Or.inl hs12
          · rw [pSlotVal_packProfile w hbaseFn_lt hs2]
            by_cases hex2 : hasBase s2
            · right; right
              obtain ⟨t2, ht2, hcs2, hlen2⟩ := hex2
              rw [hbase_at ht2 hcs2 hlen2, hdiv, (hsegDig_spec t2 ht2).2.2.1]
              intro heq
              have := hu_inj (t2 + 1) (t + 1) (by omega) (by omega)
                (hcan_eq_imp (huS (t2 + 1) (by omega)) (huS (t + 1) (by omega)) heq)
              have ht12 : t2 = t := by omega
              subst ht12; exact hs12 (hcs2.symm.trans hcs)
            · exact Or.inr (Or.inl (by simp [baseFn, hex2]))
      · exact Or.inl (by simp [baseFn, hex])
    · rw [pSlotVal_packProfile w hbaseFn_lt hs]
      by_cases hex : hasBase s
      · right
        obtain ⟨t, ht, hcs, hlen⟩ := hex
        rw [hbase_at ht hcs hlen]
        have hdip := (hR t ht).1
        obtain ⟨_, _, hdiv, hmod⟩ := hsegDig_spec t ht
        rcases hRc : R t with _ | ⟨x0, rest⟩
        · exact absurd hRc (isDipath_ne_nil hdip)
        have hx0 : x0 = u t := Option.some.inj (by simpa [hRc] using hdip.2.1)
        subst hx0
        rcases rest with _ | ⟨x1, rest'⟩
        · exfalso
          have := hu_inj t (t + 1) (by omega) (by omega)
            (Option.some.inj (by simpa [hRc] using hdip.2.2.1))
          omega
        · have hnil : rest' = [] := by
            cases rest' with
            | nil => rfl
            | cons _ _ => rw [hRc] at hlen; simp at hlen
          subst hnil
          have hx1 : x1 = u (t + 1) := Option.some.inj (by simpa [hRc] using hdip.2.2.1)
          subst hx1
          have hadj := (List.isChain_cons_cons.mp (hRc ▸ hdip.2.2.2)).1
          have hpar1 : pathParity (R t) = 1 := by rw [hRc]; simp [pathParity_eq_length]
          have hodd : (segDig t - 1) % 2 = 1 := by simpa [hpar1] using hmod
          have hin0 : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
            simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
          have hin1 : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
            simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
          rw [hdiv, ← hcs, (canonSlot_spec_of_inSep hin0).2.1, (canonSlot_spec_of_inSep hin1).2.1]
          exact ⟨hodd, hadj⟩
      · exact Or.inl (by simp [baseFn, hex])
  -- `RealizesPid ... code₀ (compFinset code₀ r') (pidComp r')` for each min comp rep `r'`!
  have hcomp_real : ∀ r' < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code₀ (compFinset w n adj v₁ v₂ v₃ v₄ code₀ r')
        (pidComp r') := by
    intro r' hr' _
    have hval_c : isValidPid w n v₁ v₂ v₃ v₄ code₀ (pidComp r') = true := by
      rw [isValidPid_eq_true_iff]
      refine ⟨hpidC_lt r', fun s hs ↦ ?_⟩
      rw [pSlotVal_packProfile w (hcompFn_lt r') hs]
      by_cases hex : hasComp r' s
      · right
        obtain ⟨t, ht, hcs, hlen, hintC⟩ := hex
        rw [hcomp_at ht hcs hlen hintC]
        have hin0 : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
          simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
        have hin1 : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
          simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
        obtain ⟨_, _, hc0⟩ := canonSlot_spec_of_inSep hin0
        obtain ⟨hlt1, _, hc1⟩ := canonSlot_spec_of_inSep hin1
        obtain ⟨_, _, hdiv, _⟩ := hsegDig_spec t ht
        refine ⟨hcs ▸ hc0, hdiv ▸ hlt1, hdiv ▸ hc1, ?_, fun s2 hs2 ↦ ?_⟩
        · intro heq; rw [hdiv] at heq
          have := hu_inj t (t + 1) (by omega) (by omega)
            (hcan_eq_imp (huS t (by omega)) (huS (t + 1) (by omega)) (hcs.trans heq))
          omega
        · by_cases hs12 : s2 = s
          · exact Or.inl hs12
          · rw [pSlotVal_packProfile w (hcompFn_lt r') hs2]
            by_cases hex2 : hasComp r' s2
            · right; right
              obtain ⟨t2, ht2, hcs2, hlen2, hintC2⟩ := hex2
              rw [hcomp_at ht2 hcs2 hlen2 hintC2, hdiv, (hsegDig_spec t2 ht2).2.2.1]
              intro heq
              have := hu_inj (t2 + 1) (t + 1) (by omega) (by omega)
                (hcan_eq_imp (huS (t2 + 1) (by omega)) (huS (t + 1) (by omega)) heq)
              have ht12 : t2 = t := by omega
              subst ht12; exact hs12 (hcs2.symm.trans hcs)
            · exact Or.inr (Or.inl (by simp [compFn, hex2]))
      · exact Or.inl (by simp [compFn, hex])
    let Q' : Fin (w + 5) → List (Fin n) := fun s ↦
      if h : hasComp r' s.val then R h.choose else []
    refine ⟨hval_c, Q', fun s hs_act ↦ ?_, fun s1 s2 hne h1 h2 x hxC hx1 hx2 ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') s.isLt] at hs_act ⊢
      have hex : hasComp r' s.val := by by_contra hno; exact hs_act (by simp [compFn, hno])
      set t := hex.choose
      obtain ⟨ht, hcs, hlen, hintC⟩ := hex.choose_spec
      have hQ'eq : Q' s = R t := by simp [Q', hex, t]
      rw [hcomp_at ht hcs hlen hintC]
      obtain ⟨_, _, hdiv, hmod⟩ := hsegDig_spec t ht
      have hin0 : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
        simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
      have hin1 : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
        simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
      rw [hdiv, hmod]
      have hu0_eq : (⟨slotVal n v₁ v₂ v₃ v₄ code₀ s.val, slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ : Fin n) =
          u t := Fin.ext (by rw [← hcs]; exact (canonSlot_spec_of_inSep hin0).2.1)
      have hu1_eq : (⟨slotVal n v₁ v₂ v₃ v₄ code₀ (canonSlot w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val),
          slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ : Fin n) = u (t + 1) :=
        Fin.ext (canonSlot_spec_of_inSep hin1).2.1
      refine ⟨slotVal_lt hn hv₁ hv₂ hv₃ hv₄, slotVal_lt hn hv₁ hv₂ hv₃ hv₄, ?_, ?_, ?_⟩
      · rw [hQ'eq, hu0_eq, hu1_eq]; exact (hR t ht).1
      · rw [hQ'eq]
        have hzm2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hzm2 (pathParity (R t)) with h0 | h0 <;> simp [h0]
      · intro x hx hxs hxt
        rw [hQ'eq] at hx
        exact hintC x hx (hu0_eq ▸ hxs) (hu1_eq ▸ hxt)
    · rw [pSlotVal_packProfile w (hcompFn_lt r') s1.isLt] at h1
      rw [pSlotVal_packProfile w (hcompFn_lt r') s2.isLt] at h2
      have hex1 : hasComp r' s1.val := by by_contra hno; exact h1 (by simp [compFn, hno])
      have hex2 : hasComp r' s2.val := by by_contra hno; exact h2 (by simp [compFn, hno])
      have hx1' : x ∈ R hex1.choose := by simpa [Q', hex1] using hx1
      have hx2' : x ∈ R hex2.choose := by simpa [Q', hex2] using hx2
      have htne : hex1.choose ≠ hex2.choose := fun h ↦
        hne (Fin.ext (hex1.choose_spec.2.1.symm.trans (h ▸ hex2.choose_spec.2.1)))
      have hxNotS : x ∉ S₀ :=
        Finset.disjoint_left.mp (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code₀ r') hxC
      exact hRdisj hex1.choose hex2.choose hex1.choose_spec.1 hex2.choose_spec.1 htne x hxNotS
        hx1' hx2'
  -- Every component profile `pidComp r'` is recorded in `finalTable`!
  let tab := finalTable w n adj v₁ v₂ v₃ v₄
  have hrow_mem : ∀ r' < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true →
      (tableRow w n tab code₀ r').getD (pidComp r') false = true := by
    intro r' hr' hmin
    have hcard : (compFinset w n adj v₁ v₂ v₃ v₄ code₀ r').card ≤ n := by
      calc (compFinset w n adj v₁ v₂ v₃ v₄ code₀ r').card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hbit := tableComplete_iter hv₁ hv₂ hv₃ hv₄ hTD bagCode hbag_lt hbag_eq n t₀ ⟨r', hr'⟩
      (pidComp r') hcard (hcomp_real r' hr' hmin)
    rw [tableRow_getD_eq_true_iff]
    exact ⟨hpidC_lt r', by simpa [tab, finalTable_eq_iterate] using hbit⟩
  -- Apply `fold_mergeMasks_complete` to `rootMask`!
  have hbm0 : (baseMask w n adj v₁ v₂ v₃ v₄ code₀).getD pid₀ false = true :=
    baseMask_getD_eq_true_iff.mpr ⟨hpid0_lt, hbase_ok⟩
  have hdisj_src : ∀ s < w + 5,
      (pSlotVal w pid₀ s ≠ 0 → ∀ r' < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true →
        pSlotVal w (pidComp r') s = 0) ∧
      (∀ r₁ < n, ∀ r₂ < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r₁ = true →
        isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) s ≠ 0 → pSlotVal w (pidComp r₂) s = 0) := by
    intro s hs
    rw [pSlotVal_packProfile w hbaseFn_lt hs]
    refine ⟨fun hact r' hr' _ ↦ ?_, fun r₁ hr1 r₂ hr2 hm1 hm2 hne hact1 ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') hs]
      have hexB : hasBase s := by by_contra hno; exact hact (by simp [baseFn, hno])
      by_contra hneC
      have hexC : hasComp r' s := by by_contra hno; exact hneC (by simp [compFn, hno])
      obtain ⟨t1, ht1, hcs1, hlen1⟩ := hexB
      obtain ⟨t2, ht2, hcs2, hlen2, _⟩ := hexC
      have := hu_inj t1 t2 (by omega) (by omega)
        (hcan_eq_imp (huS t1 (by omega)) (huS t2 (by omega)) (hcs1.trans hcs2.symm))
      subst this; omega
    · rw [pSlotVal_packProfile w (hcompFn_lt r₁) hs] at hact1
      rw [pSlotVal_packProfile w (hcompFn_lt r₂) hs]
      have hex1 : hasComp r₁ s := by by_contra hno; exact hact1 (by simp [compFn, hno])
      by_contra hne2
      have hex2 : hasComp r₂ s := by by_contra hno; exact hne2 (by simp [compFn, hno])
      obtain ⟨t1, ht1, hcs1, hlen1, hint1⟩ := hex1
      obtain ⟨t2, ht2, hcs2, _, hint2⟩ := hex2
      have := hu_inj t1 t2 (by omega) (by omega)
        (hcan_eq_imp (huS t1 (by omega)) (huS t2 (by omega)) (hcs1.trans hcs2.symm))
      subst this
      have hdip := (hR t1 ht1).1
      rcases hRc : R t1 with _ | ⟨x0, rest⟩
      · exact absurd hRc (isDipath_ne_nil hdip)
      rcases rest with _ | ⟨x1, rest'⟩
      · rw [hRc] at hlen1; simp at hlen1
      have hx0 : x0 = u t1 := Option.some.inj (by simpa [hRc] using hdip.2.1)
      subst hx0
      have hx1u : x1 ≠ u t1 := fun h ↦ (List.nodup_cons.mp (hRc ▸ hdip.1)).1 (by simp [h])
      have hx1v : x1 ≠ u (t1 + 1) := by
        intro h; subst h
        rcases rest' with _ | ⟨c, cs⟩
        · rw [hRc] at hlen1; simp at hlen1
        · have hmem : u (t1 + 1) ∈ c :: cs :=
            List.mem_of_getLast? (by simpa [hRc] using hdip.2.2.1)
          exact (List.nodup_cons.mp (List.nodup_cons.mp (hRc ▸ hdip.1)).2).1 hmem
      exact Finset.disjoint_left.mp
        (compFinset_disjoint_of_ne_minRep (r₁ := ⟨r₁, hr1⟩) (r₂ := ⟨r₂, hr2⟩) hm1 hm2
          (fun h ↦ hne (congrArg Fin.val h)))
        (hint1 x1 (by rw [hRc]; simp) hx1u hx1v) (hint2 x1 (by rw [hRc]; simp) hx1u hx1v)
  have hdisj_tgt : ∀ s1 < w + 5, ∀ s2 < w + 5,
      (pSlotVal w pid₀ s1 ≠ 0 → ∀ r' < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true →
        pSlotVal w (pidComp r') s2 ≠ 0 →
        (pSlotVal w pid₀ s1 - 1) / 2 ≠ (pSlotVal w (pidComp r') s2 - 1) / 2) ∧
      (∀ r₁ < n, ∀ r₂ < n, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r₁ = true →
        isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) s1 ≠ 0 → pSlotVal w (pidComp r₂) s2 ≠ 0 →
        (pSlotVal w (pidComp r₁) s1 - 1) / 2 ≠ (pSlotVal w (pidComp r₂) s2 - 1) / 2) := by
    intro s1 hs1 s2 hs2
    rw [pSlotVal_packProfile w hbaseFn_lt hs1]
    refine ⟨fun hact1 r' hr' _ hact2 heq ↦ ?_, fun r₁ hr1 r₂ hr2 hm1 hm2 hne hact1 hact2 heq ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') hs2] at hact2 heq
      have hex1 : hasBase s1 := by by_contra hno; exact hact1 (by simp [baseFn, hno])
      have hex2 : hasComp r' s2 := by by_contra hno; exact hact2 (by simp [compFn, hno])
      obtain ⟨t1, ht1, hcs1, hlen1⟩ := hex1
      obtain ⟨t2, ht2, hcs2, hlen2, hint2⟩ := hex2
      rw [hbase_at ht1 hcs1 hlen1, hcomp_at ht2 hcs2 hlen2 hint2,
        (hsegDig_spec t1 ht1).2.2.1, (hsegDig_spec t2 ht2).2.2.1] at heq
      have := hu_inj (t1 + 1) (t2 + 1) (by omega) (by omega)
        (hcan_eq_imp (huS (t1 + 1) (by omega)) (huS (t2 + 1) (by omega)) heq)
      have ht12 : t1 = t2 := by omega
      subst ht12; omega
    · rw [pSlotVal_packProfile w (hcompFn_lt r₁) hs1] at hact1 heq
      rw [pSlotVal_packProfile w (hcompFn_lt r₂) hs2] at hact2 heq
      have hex1 : hasComp r₁ s1 := by by_contra hno; exact hact1 (by simp [compFn, hno])
      have hex2 : hasComp r₂ s2 := by by_contra hno; exact hact2 (by simp [compFn, hno])
      obtain ⟨t1, ht1, hcs1, hlen1, hint1⟩ := hex1
      obtain ⟨t2, ht2, hcs2, hlen2, hint2⟩ := hex2
      rw [hcomp_at ht1 hcs1 hlen1 hint1, hcomp_at ht2 hcs2 hlen2 hint2,
        (hsegDig_spec t1 ht1).2.2.1, (hsegDig_spec t2 ht2).2.2.1] at heq
      have := hu_inj (t1 + 1) (t2 + 1) (by omega) (by omega)
        (hcan_eq_imp (huS (t1 + 1) (by omega)) (huS (t2 + 1) (by omega)) heq)
      have ht12 : t1 = t2 := by omega
      subst ht12
      have hdip := (hR t1 ht1).1
      rcases hRc : R t1 with _ | ⟨x0, rest⟩
      · exact absurd hRc (isDipath_ne_nil hdip)
      rcases rest with _ | ⟨x1, rest'⟩
      · rw [hRc] at hlen1; simp at hlen1
      have hx0 : x0 = u t1 := Option.some.inj (by simpa [hRc] using hdip.2.1)
      subst hx0
      have hx1u : x1 ≠ u t1 := fun h ↦ (List.nodup_cons.mp (hRc ▸ hdip.1)).1 (by simp [h])
      have hx1v : x1 ≠ u (t1 + 1) := by
        intro h; subst h
        rcases rest' with _ | ⟨c, cs⟩
        · rw [hRc] at hlen1; simp at hlen1
        · have hmem : u (t1 + 1) ∈ c :: cs :=
            List.mem_of_getLast? (by simpa [hRc] using hdip.2.2.1)
          exact (List.nodup_cons.mp (List.nodup_cons.mp (hRc ▸ hdip.1)).2).1 hmem
      exact Finset.disjoint_left.mp
        (compFinset_disjoint_of_ne_minRep (r₁ := ⟨r₁, hr1⟩) (r₂ := ⟨r₂, hr2⟩) hm1 hm2
          (fun h ↦ hne (congrArg Fin.val h)))
        (hint1 x1 (by rw [hRc]; simp) hx1u hx1v) (hint2 x1 (by rw [hRc]; simp) hx1u hx1v)
  have hrm_mem := fold_mergeMasks_complete
    (fun r' ↦ isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r')
    (fun r' ↦ tableRow w n tab code₀ r') (baseMask w n adj v₁ v₂ v₃ v₄ code₀)
    pid₀ hpid0_lt hbm0 pidComp (fun r' _ _ ↦ hpidC_lt r') hrow_mem hdisj_src hdisj_tgt
  set pidP := packProfile w fun s ↦
    if pSlotVal w pid₀ s ≠ 0 then pSlotVal w pid₀ s
    else (List.range n).foldl
      (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
          decide (pSlotVal w (pidComp r') s ≠ 0)
        then pSlotVal w (pidComp r') s else acc) 0
  have hpidP_lt : pidP < profileCard w := by
    refine packProfile_lt w fun s _ ↦ ?_
    split_ifs
    · exact pSlotVal_lt ..
    · have hflt : ∀ m, (List.range m).foldl
          (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
              decide (pSlotVal w (pidComp r') s ≠ 0)
            then pSlotVal w (pidComp r') s else acc) 0 < valBase w := by
        intro m; induction m with
        | zero => exact valBase_pos w
        | succ j ihj =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs
          · exact pSlotVal_lt ..
          · exact ihj
      exact hflt n
  -- Exact slot values of `pidP`: `segDig t` at `canonSlot code₀ (u t)` for `t < k`, `0` elsewhere!
  have hpidP_dig : ∀ s < w + 5,
      (∀ t < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s → pSlotVal w pidP s = segDig t) ∧
      ((∀ t < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val ≠ s) → pSlotVal w pidP s = 0) := by
    intro s hs
    have hfold_zero : ∀ m,
        (∀ r' < m, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true →
          pSlotVal w (pidComp r') s = 0) →
        (List.range m).foldl
          (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
              decide (pSlotVal w (pidComp r') s ≠ 0)
            then pSlotVal w (pidComp r') s else acc) 0 = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hall
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ihj fun r' hr' hm ↦ hall r' (by omega) hm]
        by_cases hmj : isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ j = true
        · simp [hall j (by omega) hmj]
        · simp [Bool.eq_false_iff.mpr hmj]
    have hfold_hit : ∀ m r₀, r₀ < m → isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r₀ = true →
        pSlotVal w (pidComp r₀) s ≠ 0 →
        (∀ r' < m, isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' = true → r' ≠ r₀ →
          pSlotVal w (pidComp r') s = 0) →
        (List.range m).foldl
          (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
              decide (pSlotVal w (pidComp r') s ≠ 0)
            then pSlotVal w (pidComp r') s else acc) 0 = pSlotVal w (pidComp r₀) s := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ j ihj =>
        intro r₀ hr0 hm0 hne0 hrest
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr0 with hlt | rfl
        · rw [ihj r₀ hlt hm0 hne0 fun r' hr' hm hne ↦ hrest r' (by omega) hm hne]
          by_cases hmj : isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ j = true
          · simp [hrest j (by omega) hmj (by omega)]
          · simp [Bool.eq_false_iff.mpr hmj]
        · simp [hm0, hne0]
    have hdig_raw : pSlotVal w pidP s =
        if pSlotVal w pid₀ s ≠ 0 then pSlotVal w pid₀ s
        else (List.range n).foldl
          (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
              decide (pSlotVal w (pidComp r') s ≠ 0)
            then pSlotVal w (pidComp r') s else acc) 0 :=
      pSlotVal_packProfile w (fun j _ ↦ by
        split_ifs
        · exact pSlotVal_lt ..
        · have hflt : ∀ m, (List.range m).foldl
              (fun acc r' ↦ if isMinCompRep w n adj v₁ v₂ v₃ v₄ code₀ r' &&
                  decide (pSlotVal w (pidComp r') j ≠ 0)
                then pSlotVal w (pidComp r') j else acc) 0 < valBase w := by
            intro m; induction m with
            | zero => exact valBase_pos w
            | succ m ihm =>
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              split_ifs
              · exact pSlotVal_lt ..
              · exact ihm
          exact hflt n) hs
    refine ⟨fun t ht hcs ↦ ?_, fun hnone ↦ ?_⟩
    · rw [hdig_raw]
      by_cases hlen : (R t).length ≤ 2
      · have hbv : pSlotVal w pid₀ s = segDig t := by
          rw [pSlotVal_packProfile w hbaseFn_lt hs]; exact hbase_at ht hcs hlen
        have hbv_ne : pSlotVal w pid₀ s ≠ 0 := by rw [hbv]; exact (hsegDig_spec t ht).2.1
        split_ifs
        exact hbv
      · have hlen2 : 2 < (R t).length := by omega
        obtain ⟨r₀, hr0min, hr0int⟩ := segment_internals_in_root_comp (hR t ht).1 hlen2 (hR t ht).2
        have hcv : pSlotVal w (pidComp r₀.val) s = segDig t := by
          rw [pSlotVal_packProfile w (hcompFn_lt r₀.val) hs]; exact hcomp_at ht hcs hlen2 hr0int
        have hne0 : pSlotVal w (pidComp r₀.val) s ≠ 0 := by rw [hcv]; exact (hsegDig_spec t ht).2.1
        have hb0 : pSlotVal w pid₀ s = 0 := by
          by_contra hbn; exact hne0 ((hdisj_src s hs).1 hbn r₀.val r₀.isLt hr0min)
        simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hfold_hit n r₀.val r₀.isLt hr0min hne0
          (fun r' hr' hm hne ↦ (hdisj_src s hs).2 r₀.val r₀.isLt r' hr' hr0min hm hne.symm hne0),
          hcv]
    · rw [hdig_raw]
      have hb0 : pSlotVal w pid₀ s = 0 := by
        rw [pSlotVal_packProfile w hbaseFn_lt hs]
        have hnb : ¬ hasBase s := fun ⟨t, ht, hcs, _⟩ ↦ hnone t ht hcs
        simp [baseFn, hnb]
      simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte]
      refine hfold_zero n fun r' _ _ ↦ ?_
      rw [pSlotVal_packProfile w (hcompFn_lt r') hs]
      have hnc : ¬ hasComp r' s := fun ⟨t, ht, hcs, _, _⟩ ↦ hnone t ht hcs
      simp [compFn, hnc]
  -- Check `isValidPid ... code₀ pidP = true` and `acceptsPid ... p code₀ pidP = true`!
  have hpidP_valid : isValidPid w n v₁ v₂ v₃ v₄ code₀ pidP = true := by
    rw [isValidPid_eq_true_iff]
    refine ⟨hpidP_lt, fun s hs ↦ ?_⟩
    by_cases hex : ∃ t < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val = s
    · right
      obtain ⟨t, ht, hcs⟩ := hex
      rw [(hpidP_dig s hs).1 t ht hcs]
      have hin0 : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
        simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
      have hin1 : inSep w n v₁ v₂ v₃ v₄ code₀ (u (t + 1)).val = true := by
        simpa [S₀, mem_sepFinset_iff] using huS (t + 1) (by omega)
      obtain ⟨_, _, hc0⟩ := canonSlot_spec_of_inSep hin0
      obtain ⟨hlt1, _, hc1⟩ := canonSlot_spec_of_inSep hin1
      obtain ⟨_, _, hdiv, _⟩ := hsegDig_spec t ht
      refine ⟨hcs ▸ hc0, hdiv ▸ hlt1, hdiv ▸ hc1, ?_, fun s2 hs2 ↦ ?_⟩
      · intro heq; rw [hdiv] at heq
        have := hu_inj t (t + 1) (by omega) (by omega)
          (hcan_eq_imp (huS t (by omega)) (huS (t + 1) (by omega)) (hcs.trans heq))
        omega
      · by_cases hs12 : s2 = s
        · exact Or.inl hs12
        · by_cases hex2 : ∃ t2 < k, canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t2).val = s2
          · right; right
            obtain ⟨t2, ht2, hcs2⟩ := hex2
            rw [(hpidP_dig s2 hs2).1 t2 ht2 hcs2, hdiv, (hsegDig_spec t2 ht2).2.2.1]
            intro heq
            have := hu_inj (t2 + 1) (t + 1) (by omega) (by omega)
              (hcan_eq_imp (huS (t2 + 1) (by omega)) (huS (t + 1) (by omega)) heq)
            have ht12 : t2 = t := by omega
            subst ht12; exact hs12 (hcs2.symm.trans hcs)
          · exact Or.inr (Or.inl ((hpidP_dig s2 hs2).2 fun t2 ht2 hcs2 ↦ hex2 ⟨t2, ht2, hcs2⟩))
    · exact Or.inl ((hpidP_dig s hs).2 fun t ht hcs ↦ hex ⟨t, ht, hcs⟩)
  have hacc : acceptsPid w n v₁ v₂ v₃ v₄ p code₀ pidP = true := by
    have hk_le : k ≤ w + 5 := by
      let fcan : Fin (k + 1) → Fin (w + 5) := fun t ↦
        ⟨canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t.val).val,
          (canonSlot_spec_of_inSep (by simpa [S₀, mem_sepFinset_iff] using huS t.val (by omega))).1⟩
      have hinj : Function.Injective fcan := fun x y hxy ↦ Fin.ext <|
        hu_inj x.val y.val (by omega) (by omega) <| hcan_eq_imp
          (huS x.val (by omega)) (huS y.val (by omega)) (congrArg Fin.val hxy)
      have := Fintype.card_le_of_injective fcan hinj
      simp only [Fintype.card_fin] at this; omega
    let seq (t : ℕ) : ℕ := canonSlot w n v₁ v₂ v₃ v₄ code₀ (u t).val
    let pars (t : ℕ) : Bool :=
      (List.range t).foldl (fun acc s ↦ xor acc (decide (pathParity (R s) = 1))) false
    have hpk : pars k = p := by
      have hzm := zmod2_foldl_eq_bool_xor (fun s ↦ pathParity (R s)) k
      rw [← hRpar, hPpar] at hzm
      dsimp only [pars]
      cases h1 : (List.range k).foldl
          (fun acc s ↦ acc ^^ decide (pathParity (R s) = 1)) false <;> cases p
      · rfl
      · rw [h1] at hzm; exact absurd hzm (by decide)
      · rw [h1] at hzm; exact absurd hzm (by decide)
      · rfl
    have hwalk := acceptStep_complete_walk (w := w) (pid := pidP)
      (i₁ := canonSlot w n v₁ v₂ v₃ v₄ code₀ v₁)
      (i₂ := canonSlot w n v₁ v₂ v₃ v₄ code₀ v₂)
      (i₃ := canonSlot w n v₁ v₂ v₃ v₄ code₀ v₃)
      (i₄ := canonSlot w n v₁ v₂ v₃ v₄ code₀ v₄)
      (p := p) hk1 hk_le hab hbk seq pars
      (by simp [seq, hu0]) (by simp [seq, huk]) (by simp [seq, hua]) (by simp [seq, hub])
      (fun x y hx hy heq ↦ hu_inj x y hx hy (hcan_eq_imp (huS x hx) (huS y hy) heq))
      rfl hpk
      (fun t ht ↦ by
        have hin : inSep w n v₁ v₂ v₃ v₄ code₀ (u t).val = true := by
          simpa [S₀, mem_sepFinset_iff] using huS t (by omega)
        have hlt := (canonSlot_spec_of_inSep hin).1
        have hdig := (hpidP_dig (seq t) hlt).1 t ht rfl
        obtain ⟨_, hne, hdiv, hmod⟩ := hsegDig_spec t ht
        refine ⟨by rw [hdig]; exact hne, by rw [hdig, hdiv], ?_⟩
        rw [hdig, hmod]
        simp only [pars, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil])
    have hi23 : canonSlot w n v₁ v₂ v₃ v₄ code₀ v₂ ≠ canonSlot w n v₁ v₂ v₃ v₄ code₀ v₃ := fun h ↦
      hv23 (congrArg Fin.val (hcan_eq_imp hv2S hv3S h))
    rw [acceptsPid_eq_true_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwalk
    exact ⟨hpidP_valid, hi23, hwalk.1.1.1.1, hwalk.1.1.1.2, hwalk.1.1.2, hwalk.1.2, hwalk.2⟩
  -- Assemble final `decideThreeDPTP = true`.
  rw [decideThreeDPTP_eq_true_iff_exists]
  exact ⟨hv₁, hv₂, hv₃, hv₄, hv23, code₀, hbag_lt t₀, pidP, hpidP_lt, hrm_mem, hacc⟩

/-- **Exact decision characterization on bounded-treewidth digraphs**: whenever
`underlyingGraph (digraphOfBits n adj)` has treewidth at most `w`, `decideThreeDPTP` returns `true`
if and only if the four terminals are in range and `HasThreeDPTP` holds. -/
theorem decideThreeDPTP_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ} {p : Bool}
    (htw : (underlyingGraph (digraphOfBits n adj)).HasTreewidthLe w) :
    decideThreeDPTP w n adj v₁ v₂ v₃ v₄ p = true ↔
      ∃ (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n),
        HasThreeDPTP (digraphOfBits n adj) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ ⟨v₄, hv₄⟩
          (if p then 1 else 0) :=
  ⟨decideThreeDPTP_sound, fun ⟨hv₁, hv₂, hv₃, hv₄, hsol⟩ ↦
    decideThreeDPTP_complete hv₁ hv₂ hv₃ hv₄ htw hsol⟩

end SeparatorProfileComplete

end Papers.arxiv_2407_00237
