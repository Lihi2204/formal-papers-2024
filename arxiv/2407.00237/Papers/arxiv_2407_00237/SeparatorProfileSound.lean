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



public import Papers.arxiv_2407_00237.SeparatorProfileDefs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1b): Unconditional Soundness of the Separator-Profile DP

Proves unconditional soundness of `mergePid`, `projectPidVal`, `combineChildren`, `stepTable`,
`finalTable`, `rootMask`, `acceptsPid`, and `decideThreeDPTP` (`decideThreeDPTP_sound`).

## Main results

* `Papers.arxiv_2407_00237.realizesPid_mergePid`
* `Papers.arxiv_2407_00237.realizesPid_projectPidVal`
* `Papers.arxiv_2407_00237.tableSound_finalTable`
* `Papers.arxiv_2407_00237.decideThreeDPTP_sound`
-/

public section

namespace Papers.arxiv_2407_00237

section SeparatorProfileSound

/-- Soundness of disjoint-region profile merging (`mergePid`). -/
theorem realizesPid_mergePid {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {C₁ C₂ : Finset (Fin n)} (hdisjC : Disjoint C₁ C₂)
    (hdisjS : Disjoint (C₁ ∪ C₂) (sepFinset w n v₁ v₂ v₃ v₄ code))
    {pid₁ pid₂ : ℕ}
    (h1 : RealizesPid w n adj v₁ v₂ v₃ v₄ code C₁ pid₁)
    (h2 : RealizesPid w n adj v₁ v₂ v₃ v₄ code C₂ pid₂)
    (hcan : canMergePid w pid₁ pid₂ = true) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code (C₁ ∪ C₂) (mergePid w pid₁ pid₂) := by
  obtain ⟨hval1, Q₁, hQ₁, hdisj₁⟩ := h1
  obtain ⟨hval2, Q₂, hQ₂, hdisj₂⟩ := h2
  obtain ⟨_, hv1⟩ := isValidPid_elim hval1
  obtain ⟨_, hv2⟩ := isValidPid_elim hval2
  rw [canMergePid_eq_true_iff] at hcan
  have hf_lt : ∀ i < w + 5,
      (if decide (pSlotVal w pid₁ i = 0) then pSlotVal w pid₂ i else pSlotVal w pid₁ i) <
        valBase w := fun i _ ↦ by
    split_ifs <;> exact pSlotVal_lt ..
  have hdig : ∀ i < w + 5,
      pSlotVal w (mergePid w pid₁ pid₂) i =
        if pSlotVal w pid₁ i = 0 then pSlotVal w pid₂ i else pSlotVal w pid₁ i := by
    intro i hi
    simpa [mergePid_eq_packProfile] using pSlotVal_packProfile w hf_lt hi
  have hval_m : isValidPid w n v₁ v₂ v₃ v₄ code (mergePid w pid₁ pid₂) = true := by
    rw [isValidPid_eq_true_iff]
    refine ⟨packProfile_lt w hf_lt, fun i hi ↦ ?_⟩
    rw [hdig i hi]
    by_cases h10 : pSlotVal w pid₁ i = 0
    · simp only [h10, ↓reduceIte]
      by_cases h20 : pSlotVal w pid₂ i = 0
      · exact Or.inl h20
      · right
        obtain ⟨hcanI, hjlt, hcanJ, hij, hinj2⟩ := hv2 i hi h20
        refine ⟨hcanI, hjlt, hcanJ, hij, fun i' hi' ↦ ?_⟩
        by_cases hii' : i' = i
        · exact Or.inl hii'
        · rw [hdig i' hi']
          by_cases h1' : pSlotVal w pid₁ i' = 0
          · simp only [h1', ↓reduceIte]
            by_cases h2' : pSlotVal w pid₂ i' = 0
            · exact Or.inr (Or.inl h2')
            · exact Or.inr (Or.inr fun heq ↦ hii' (hinj2 i' hi' h2' heq))
          · simp only [h1', ↓reduceIte]
            rcases hcan.2 i' hi' with hbad | hpair
            · exact absurd hbad h1'
            · rcases hpair i hi with hbad2 | hne
              · exact absurd hbad2 h20
              · exact Or.inr (Or.inr hne)
    · simp only [h10, ↓reduceIte]
      right
      obtain ⟨hcanI, hjlt, hcanJ, hij, hinj1⟩ := hv1 i hi h10
      refine ⟨hcanI, hjlt, hcanJ, hij, fun i' hi' ↦ ?_⟩
      by_cases hii' : i' = i
      · exact Or.inl hii'
      · rw [hdig i' hi']
        by_cases h1' : pSlotVal w pid₁ i' = 0
        · simp only [h1', ↓reduceIte]
          by_cases h2' : pSlotVal w pid₂ i' = 0
          · exact Or.inr (Or.inl h2')
          · rcases hcan.2 i hi with hbad | hpair
            · exact absurd hbad h10
            · rcases hpair i' hi' with hbad2 | hne
              · exact absurd hbad2 h2'
              · exact Or.inr (Or.inr hne.symm)
        · simp only [h1', ↓reduceIte]
          exact Or.inr (Or.inr fun heq ↦ hii' (hinj1 i' hi' h1' heq))
  let Q : Fin (w + 5) → List (Fin n) := fun i ↦
    if pSlotVal w pid₁ i.val = 0 then Q₂ i else Q₁ i
  have hnotS : ∀ x ∈ C₁ ∪ C₂, ∀ k < w + 5,
      ∀ hk : slotVal n v₁ v₂ v₃ v₄ code k < n, x ≠ ⟨_, hk⟩ := by
    intro x hx k hk hlt heq
    have hmS : (⟨_, hlt⟩ : Fin n) ∈ sepFinset w n v₁ v₂ v₃ v₄ code := by
      simp only [mem_sepFinset_iff, inSep_eq_true_iff]
      exact ⟨k, hk, rfl⟩
    exact Finset.disjoint_left.mp hdisjS hx (heq ▸ hmS)
  refine ⟨hval_m, Q, fun i hi ↦ ?_, fun i₁ i₂ hne hact1 hact2 x hxC hx1 hx2 ↦ ?_⟩
  · rw [hdig i.val i.isLt] at hi ⊢
    by_cases h10 : pSlotVal w pid₁ i.val = 0
    · simp only [h10, ↓reduceIte] at hi ⊢
      obtain ⟨hs, ht, hdip, hpar, hint⟩ := hQ₂ i hi
      exact ⟨hs, ht, by simpa [Q, h10] using hdip, by simpa [Q, h10] using hpar,
        fun x hx hxs hxt ↦ Finset.mem_union_right _ (hint x (by simpa [Q, h10] using hx) hxs hxt)⟩
    · simp only [h10, ↓reduceIte] at hi ⊢
      obtain ⟨hs, ht, hdip, hpar, hint⟩ := hQ₁ i hi
      exact ⟨hs, ht, by simpa [Q, h10] using hdip, by simpa [Q, h10] using hpar,
        fun x hx hxs hxt ↦ Finset.mem_union_left _ (hint x (by simpa [Q, h10] using hx) hxs hxt)⟩
  · rw [hdig i₁.val i₁.isLt] at hact1
    rw [hdig i₂.val i₂.isLt] at hact2
    by_cases h1_0 : pSlotVal w pid₁ i₁.val = 0 <;> by_cases h2_0 : pSlotVal w pid₁ i₂.val = 0
    · simp only [h1_0, ↓reduceIte] at hact1
      simp only [h2_0, ↓reduceIte] at hact2
      simp only [Q, h1_0, h2_0, ↓reduceIte] at hx1 hx2
      obtain ⟨hs1, ht1, _, _, hint1⟩ := hQ₂ i₁ hact1
      have hj1 := (hv2 i₁.val i₁.isLt hact1).2.1
      have hxC2 : x ∈ C₂ :=
        hint1 x hx1 (hnotS x hxC i₁.val i₁.isLt hs1) (hnotS x hxC _ hj1 ht1)
      exact hdisj₂ i₁ i₂ hne hact1 hact2 x hxC2 hx1 hx2
    · simp only [h1_0, ↓reduceIte] at hact1
      simp only [h2_0, ↓reduceIte] at hact2
      simp only [Q, h1_0, h2_0, ↓reduceIte] at hx1 hx2
      obtain ⟨hs1, ht1, _, _, hint1⟩ := hQ₂ i₁ hact1
      obtain ⟨hs2, ht2, _, _, hint2⟩ := hQ₁ i₂ hact2
      have hj1 := (hv2 i₁.val i₁.isLt hact1).2.1
      have hj2 := (hv1 i₂.val i₂.isLt hact2).2.1
      have hxC2 : x ∈ C₂ :=
        hint1 x hx1 (hnotS x hxC i₁.val i₁.isLt hs1) (hnotS x hxC _ hj1 ht1)
      have hxC1 : x ∈ C₁ :=
        hint2 x hx2 (hnotS x hxC i₂.val i₂.isLt hs2) (hnotS x hxC _ hj2 ht2)
      exact Finset.disjoint_left.mp hdisjC hxC1 hxC2
    · simp only [h1_0, ↓reduceIte] at hact1
      simp only [h2_0, ↓reduceIte] at hact2
      simp only [Q, h1_0, h2_0, ↓reduceIte] at hx1 hx2
      obtain ⟨hs1, ht1, _, _, hint1⟩ := hQ₁ i₁ hact1
      obtain ⟨hs2, ht2, _, _, hint2⟩ := hQ₂ i₂ hact2
      have hj1 := (hv1 i₁.val i₁.isLt hact1).2.1
      have hj2 := (hv2 i₂.val i₂.isLt hact2).2.1
      have hxC1 : x ∈ C₁ :=
        hint1 x hx1 (hnotS x hxC i₁.val i₁.isLt hs1) (hnotS x hxC _ hj1 ht1)
      have hxC2 : x ∈ C₂ :=
        hint2 x hx2 (hnotS x hxC i₂.val i₂.isLt hs2) (hnotS x hxC _ hj2 ht2)
      exact Finset.disjoint_left.mp hdisjC hxC1 hxC2
    · simp only [h1_0, ↓reduceIte] at hact1
      simp only [h2_0, ↓reduceIte] at hact2
      simp only [Q, h1_0, h2_0, ↓reduceIte] at hx1 hx2
      obtain ⟨hs1, ht1, _, _, hint1⟩ := hQ₁ i₁ hact1
      have hj1 := (hv1 i₁.val i₁.isLt hact1).2.1
      have hxC1 : x ∈ C₁ :=
        hint1 x hx1 (hnotS x hxC i₁.val i₁.isLt hs1) (hnotS x hxC _ hj1 ht1)
      exact hdisj₁ i₁ i₂ hne hact1 hact2 x hxC1 hx1 hx2

/-- Soundness of `mergeMasks`. -/
theorem realizesPid_of_mergeMasks {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {C₁ C₂ : Finset (Fin n)} (hdisjC : Disjoint C₁ C₂)
    (hdisjS : Disjoint (C₁ ∪ C₂) (sepFinset w n v₁ v₂ v₃ v₄ code))
    {m₁ m₂ : List Bool}
    (h1 : ∀ pid < profileCard w, m₁.getD pid false = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code C₁ pid)
    (h2 : ∀ pid < profileCard w, m₂.getD pid false = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code C₂ pid)
    {pid : ℕ} (hpid : pid < profileCard w)
    (hm : (mergeMasks w m₁ m₂).getD pid false = true) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code (C₁ ∪ C₂) pid := by
  rw [mergeMasks_getD_eq_true_iff] at hm
  obtain ⟨_, pid₁, hp1, hm1, pid₂, hp2, hm2, hcan, rfl⟩ := hm
  exact realizesPid_mergePid hdisjC hdisjS (h1 pid₁ hp1 hm1) (h2 pid₂ hp2 hm2) hcan

/-- Helper: trace `followStep` iterations from `init` into an explicit chain of `pid'`-steps. -/
private theorem followStep_extract_chain {w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ}
    {cm : List Bool} {k₀ : ℕ} {q₀ : Bool}
    (hdone : ((followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5]
      ((k₀, q₀), (false, true))).2 = (true, true)) :
    let res := (followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5] ((k₀, q₀), (false, true))
    ∃ (m : ℕ) (seq : ℕ → ℕ) (pars : ℕ → Bool),
      1 ≤ m ∧ m ≤ w + 5 ∧
      seq 0 = k₀ ∧ pars 0 = q₀ ∧
      (∀ t < m - 1,
        inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) = false ∧
        cm.getD (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) false = true ∧
        pSlotVal w pid' (seq t) ≠ 0 ∧
        seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2 ∧
        pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid' (seq t) - 1) % 2 = 1))) ∧
      inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) = true ∧
      canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) = res.1.1 ∧
      res.1.1 ≠ i ∧ pars (m - 1) = res.1.2 := by
  let f := followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm
  have hf_fixed : ∀ st : (ℕ × Bool) × (Bool × Bool),
      (!st.2.2 || st.2.1) = true → ∀ r, f^[r] st = st := by
    intro st hst r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply]
      have h1 : f st = st := followStep_of_done_or_not_ok hst
      rw [h1, ihr]
  have haux : ∀ r (k : ℕ) (q : Bool),
      (f^[r] ((k, q), (false, true))).2 = (true, true) →
      ∃ (m : ℕ) (seq : ℕ → ℕ) (pars : ℕ → Bool),
        1 ≤ m ∧ m ≤ r ∧
        seq 0 = k ∧ pars 0 = q ∧
        (∀ t < m - 1,
          inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) = false ∧
          cm.getD (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) false = true ∧
          pSlotVal w pid' (seq t) ≠ 0 ∧
          seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2 ∧
          pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid' (seq t) - 1) % 2 = 1))) ∧
        inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) = true ∧
        canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) =
          (f^[r] ((k, q), (false, true))).1.1 ∧
        (f^[r] ((k, q), (false, true))).1.1 ≠ i ∧
        pars (m - 1) = (f^[r] ((k, q), (false, true))).1.2 := by
    intro r
    induction r with
    | zero => intro k q h; simp at h
    | succ r ih =>
      intro k q h
      rw [Function.iterate_succ_apply] at h ⊢
      have hstep_eq : f ((k, q), (false, true)) =
          let u := slotVal n v₁ v₂ v₃ v₄ code' k
          if inSep w n v₁ v₂ v₃ v₄ code u then
            let j := canonSlot w n v₁ v₂ v₃ v₄ code u
            if j = i then ((0, false), (true, false)) else ((j, q), (true, true))
          else if cm.getD u false then
            let v := pSlotVal w pid' k
            if v = 0 then ((0, false), (true, false))
            else (((v - 1) / 2, xor q (decide ((v - 1) % 2 = 1))), (false, true))
          else ((0, false), (true, false)) := followStep_active ..
      rw [hstep_eq] at h ⊢
      dsimp only at h ⊢
      by_cases hin : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' k) = true
      · simp only [hin, ↓reduceIte] at h ⊢
        by_cases hji : canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' k) = i
        · simp only [hji, ↓reduceIte] at h
          rw [hf_fixed ((0, false), (true, false)) (by decide) r] at h
          simp at h
        · simp only [hji, ↓reduceIte] at h ⊢
          rw [hf_fixed _ (by simp) r]
          refine ⟨1, fun _ ↦ k, fun _ ↦ q, le_rfl, Nat.succ_pos r, rfl, rfl,
            fun _ ht ↦ by omega, hin, rfl, hji, rfl⟩
      · have hinF : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' k) = false :=
          Bool.eq_false_iff.mpr hin
        simp only [hinF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hcm : cm.getD (slotVal n v₁ v₂ v₃ v₄ code' k) false = true
        · simp only [hcm, ↓reduceIte] at h ⊢
          by_cases hv0 : pSlotVal w pid' k = 0
          · simp only [hv0, ↓reduceIte] at h
            rw [hf_fixed ((0, false), (true, false)) (by decide) r] at h
            simp at h
          · simp only [hv0, ↓reduceIte] at h ⊢
            obtain ⟨m', seq', pars', hm1, hmr, hs0, hp0, hsteps, hin_end, hcan_end, hne_i,
              hpar_end⟩ := ih ((pSlotVal w pid' k - 1) / 2)
                (xor q (decide ((pSlotVal w pid' k - 1) % 2 = 1))) h
            refine ⟨m' + 1, fun t ↦ if t = 0 then k else seq' (t - 1),
              fun t ↦ if t = 0 then q else pars' (t - 1), by omega, by omega, rfl, rfl, ?_,
              ?_, ?_, hne_i, ?_⟩
            · intro t ht
              cases t with
              | zero =>
                refine ⟨hinF, hcm, hv0, by simpa using hs0, by simpa using hp0⟩
              | succ t' =>
                simpa using hsteps t' (by omega)
            · have hm0 : m' ≠ 0 := by omega
              simpa [hm0] using hin_end
            · have hm0 : m' ≠ 0 := by omega
              simpa [hm0] using hcan_end
            · have hm0 : m' ≠ 0 := by omega
              simpa [hm0] using hpar_end
        · have hcmF : cm.getD (slotVal n v₁ v₂ v₃ v₄ code' k) false = false :=
            Bool.eq_false_iff.mpr hcm
          simp only [hcmF, Bool.false_eq_true, ↓reduceIte] at h
          rw [hf_fixed ((0, false), (true, false)) (by decide) r] at h
          simp at h
  exact haux (w + 5) k₀ q₀ hdone

/-- Helper: concatenate a chain of `Q' (seq t)` segments along distinct canonical slots of `code'`
into a single simple dipath with internal vertices in `C`. -/
private theorem concat_chain_dipath {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code' pid' : ℕ}
    {C : Finset (Fin n)}
    (Q' : Fin (w + 5) → List (Fin n))
    (hQ' : ∀ (i : Fin (w + 5)), pSlotVal w pid' i.val ≠ 0 →
      ∃ (hi : slotVal n v₁ v₂ v₃ v₄ code' i.val < n)
        (hj : slotVal n v₁ v₂ v₃ v₄ code' ((pSlotVal w pid' i.val - 1) / 2) < n),
        (digraphOfBits n adj).IsDipath ⟨_, hi⟩ ⟨_, hj⟩ (Q' i) ∧
        pathParity (Q' i) = (if decide ((pSlotVal w pid' i.val - 1) % 2 = 1) then 1 else 0) ∧
        ∀ x ∈ Q' i, x ≠ ⟨_, hi⟩ → x ≠ ⟨_, hj⟩ → x ∈ C \ sepFinset w n v₁ v₂ v₃ v₄ code')
    (hdisjQ' : ∀ (i₁ i₂ : Fin (w + 5)), i₁ ≠ i₂ →
      pSlotVal w pid' i₁.val ≠ 0 → pSlotVal w pid' i₂.val ≠ 0 →
      ∀ x ∈ C \ sepFinset w n v₁ v₂ v₃ v₄ code', x ∈ Q' i₁ → x ∈ Q' i₂ → False)
    (m : ℕ) (hm : 1 ≤ m) (seq : ℕ → ℕ) (pars : ℕ → Bool)
    (hseq_lt : ∀ t ≤ m, seq t < w + 5)
    (hseq_can : ∀ t ≤ m, isCanonSlot n v₁ v₂ v₃ v₄ code' (seq t) = true)
    (hseq_inj : ∀ a b, a ≤ m → b ≤ m → seq a = seq b → a = b)
    (hseq_step : ∀ t < m,
      pSlotVal w pid' (seq t) ≠ 0 ∧
      seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2 ∧
      pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid' (seq t) - 1) % 2 = 1)))
    (hp0 : pars 0 = false)
    (hmid_inC : ∀ t, 0 < t → t < m →
      ∃ ht : slotVal n v₁ v₂ v₃ v₄ code' (seq t) < n, (⟨_, ht⟩ : Fin n) ∈ C) :
    ∃ (hs : slotVal n v₁ v₂ v₃ v₄ code' (seq 0) < n)
      (ht : slotVal n v₁ v₂ v₃ v₄ code' (seq m) < n)
      (P : List (Fin n)),
      (digraphOfBits n adj).IsDipath ⟨_, hs⟩ ⟨_, ht⟩ P ∧
      pathParity P = (if pars m then 1 else 0) ∧
      (∀ x ∈ P, x ≠ ⟨_, hs⟩ → x ≠ ⟨_, ht⟩ → x ∈ C) ∧
      (∀ x ∈ P, x ≠ ⟨_, hs⟩ → x ≠ ⟨_, ht⟩ →
        (∃ t, 0 < t ∧ t < m ∧ x.val = slotVal n v₁ v₂ v₃ v₄ code' (seq t)) ∨
        (∃ t : ℕ, ∃ htm : t < m, x ∈ C \ sepFinset w n v₁ v₂ v₃ v₄ code' ∧
          x ∈ Q' ⟨seq t, hseq_lt t (Nat.le_of_lt htm)⟩)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · -- `m + 1 = 1`: single segment `Q' (seq 0)`.
      obtain ⟨hact0, hs1, hp1⟩ := hseq_step 0 (by omega)
      obtain ⟨h0lt, h1lt, hdip, hpar, hint⟩ := hQ' ⟨seq 0, hseq_lt 0 (by omega)⟩ hact0
      have h1lt' : slotVal n v₁ v₂ v₃ v₄ code' (seq 1) < n := by rw [hs1]; exact h1lt
      refine ⟨h0lt, h1lt', Q' ⟨seq 0, hseq_lt 0 (by omega)⟩, ?_, ?_, ?_, ?_⟩
      · simpa [hs1] using hdip
      · rw [hpar, hp1, hp0, Bool.false_xor]
      · intro x hx hxs hxt
        exact (Finset.mem_sdiff.mp (hint x hx hxs (by simpa [hs1] using hxt))).1
      · intro x hx hxs hxt
        right
        exact ⟨0, by omega, hint x hx hxs (by simpa [hs1] using hxt), hx⟩
    · -- Inductive step from `m' + 1` to `m' + 2`.
      have hm1 : 1 ≤ m' + 1 := by omega
      obtain ⟨hs0, hsm, P₁, hP₁, hpar1, hint1, hsrc1⟩ :=
        ih hm1 (fun t ht ↦ hseq_lt t (by omega))
          (fun t ht ↦ hseq_can t (by omega))
          (fun a b ha hb heq ↦ hseq_inj a b (by omega) (by omega) heq)
          (fun t ht ↦ hseq_step t (by omega))
          (fun t ht1 ht2 ↦ hmid_inC t ht1 (by omega))
      obtain ⟨hactm, hsm2, hpm2⟩ := hseq_step (m' + 1) (by omega)
      obtain ⟨hmlt, h2lt, hQseg, hQpar, hQint⟩ :=
        hQ' ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩ hactm
      have h2lt' : slotVal n v₁ v₂ v₃ v₄ code' (seq (m' + 2)) < n := by rw [hsm2]; exact h2lt
      have hQseg' : (digraphOfBits n adj).IsDipath ⟨_, hsm⟩ ⟨_, h2lt'⟩
          (Q' ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩) := by
        simpa [hsm2] using hQseg
      have hdisj_seg : ∀ x, x ∈ P₁ → x ∈ Q' ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩ →
          x = ⟨_, hsm⟩ := by
        intro x hx1 hx2
        by_contra hxne
        have hnotS'_seg : ∀ y ∈ Q' ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩,
            y ≠ ⟨_, hsm⟩ → y ≠ ⟨_, h2lt'⟩ → y ∈ C \ sepFinset w n v₁ v₂ v₃ v₄ code' :=
          fun y hy h1 h2 ↦ hQint y hy h1 (by simpa [hsm2] using h2)
        have hmemS' : ∀ t ≤ m' + 2, ∀ hlt : slotVal n v₁ v₂ v₃ v₄ code' (seq t) < n,
            (⟨_, hlt⟩ : Fin n) ∈ sepFinset w n v₁ v₂ v₃ v₄ code' := fun t ht _ ↦ by
          simp only [mem_sepFinset_iff, inSep_eq_true_iff]
          exact ⟨seq t, hseq_lt t ht, rfl⟩
        by_cases hx0 : x = ⟨_, hs0⟩
        · subst hx0
          by_cases hx2end : (⟨_, hs0⟩ : Fin n) = ⟨_, h2lt'⟩
          · have hEq := slotVal_inj_of_isCanon (hseq_can 0 (by omega))
              (hseq_can (m' + 2) le_rfl) (congrArg Fin.val hx2end)
            have := hseq_inj 0 (m' + 2) (by omega) le_rfl hEq; omega
          · exact (Finset.mem_sdiff.mp (hnotS'_seg _ hx2 hxne hx2end)).2
              (hmemS' 0 (by omega) hs0)
        · rcases hsrc1 x hx1 hx0 hxne with ⟨t, ht0, htm, hxt⟩ | ⟨t, htm, hxCS, hxQt⟩
          · by_cases hx2end : x = ⟨_, h2lt'⟩
            · have hEq := slotVal_inj_of_isCanon (hseq_can t (by omega))
                (hseq_can (m' + 2) le_rfl) (hxt.symm.trans (congrArg Fin.val hx2end))
              have := hseq_inj t (m' + 2) (by omega) le_rfl hEq; omega
            · have hxS' : x ∈ sepFinset w n v₁ v₂ v₃ v₄ code' := by
                simp only [mem_sepFinset_iff,
                  inSep_eq_true_iff]
                exact ⟨seq t, hseq_lt t (by omega), hxt.symm⟩
              exact (Finset.mem_sdiff.mp (hnotS'_seg x hx2 hxne hx2end)).2 hxS'
          · have hx_n2 : x ≠ ⟨_, h2lt'⟩ := fun heq ↦
              (Finset.mem_sdiff.mp hxCS).2 (heq ▸ hmemS' (m' + 2) le_rfl h2lt')
            have hne_idx : (⟨seq t, hseq_lt t (by omega)⟩ : Fin (w + 5)) ≠
                ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩ := fun heq ↦ by
              have := hseq_inj t (m' + 1) (by omega) (by omega) (congrArg Fin.val heq)
              omega
            exact hdisjQ' _ _ hne_idx (hseq_step t (by omega)).1 hactm x hxCS hxQt hx2
      obtain ⟨hcat, hcat_par⟩ := isDipath_append_of_inter_eq hP₁ hQseg' hdisj_seg
      refine ⟨hs0, h2lt', P₁ ++ (Q' ⟨seq (m' + 1), hseq_lt (m' + 1) (by omega)⟩).tail,
        hcat, ?_, ?_, ?_⟩
      · rw [hcat_par, hpar1, hQpar, hpm2]
        cases pars (m' + 1) <;> cases decide ((pSlotVal w pid' (seq (m' + 1)) - 1) % 2 = 1) <;>
          decide
      · intro x hx hxs hxt
        rcases List.mem_append.mp hx with hx1 | hx2
        · by_cases hxm : x = ⟨_, hsm⟩
          · obtain ⟨_, hmC⟩ := hmid_inC (m' + 1) (by omega) (by omega)
            exact hxm ▸ hmC
          · exact hint1 x hx1 hxs hxm
        · have hx2' := List.mem_of_mem_tail hx2
          by_cases hxm : x = ⟨_, hsm⟩
          · obtain ⟨_, hmC⟩ := hmid_inC (m' + 1) (by omega) (by omega)
            exact hxm ▸ hmC
          · exact (Finset.mem_sdiff.mp (hQint x hx2' hxm (by simpa [hsm2] using hxt))).1
      · intro x hx hxs hxt
        rcases List.mem_append.mp hx with hx1 | hx2
        · by_cases hxm : x = ⟨_, hsm⟩
          · left; exact ⟨m' + 1, by omega, by omega, congrArg Fin.val hxm⟩
          · rcases hsrc1 x hx1 hxs hxm with ⟨t, ht0, htm, hxt'⟩ | ⟨t, htm, hxCS, hxQt⟩
            · left; exact ⟨t, ht0, by omega, hxt'⟩
            · right; exact ⟨t, by omega, hxCS, hxQt⟩
        · have hx2' := List.mem_of_mem_tail hx2
          by_cases hxm : x = ⟨_, hsm⟩
          · left; exact ⟨m' + 1, by omega, by omega, congrArg Fin.val hxm⟩
          · right
            exact ⟨m' + 1, by omega, hQint x hx2' hxm (by simpa [hsm2] using hxt), hx2'⟩

/-- Bundled chain witness produced by `followStep` for a single active projected slot. -/
private structure ProjChain (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code' code pid' pid : ℕ)
    (C : Finset (Fin n)) (Q' : Fin (w + 5) → List (Fin n)) (i : Fin (w + 5)) where
  m : ℕ
  seq : ℕ → ℕ
  hs : slotVal n v₁ v₂ v₃ v₄ code i.val < n
  ht : slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) < n
  P : List (Fin n)
  hm1 : 1 ≤ m
  hm_le : m ≤ w + 5
  hs0_eq : slotVal n v₁ v₂ v₃ v₄ code' (seq 0) = slotVal n v₁ v₂ v₃ v₄ code i.val
  hseq_lt_can : ∀ t ≤ m, seq t < w + 5 ∧ isCanonSlot n v₁ v₂ v₃ v₄ code' (seq t) = true
  hstep : ∀ t < m, pSlotVal w pid' (seq t) ≠ 0 ∧ seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2
  hmid_notS : ∀ t, 0 < t → t < m →
    inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) = false
  hP : (digraphOfBits n adj).IsDipath ⟨_, hs⟩ ⟨_, ht⟩ P
  hPpar : pathParity P = (if decide ((pSlotVal w pid i.val - 1) % 2 = 1) then 1 else 0)
  hPint : ∀ x ∈ P, x ≠ ⟨_, hs⟩ → x ≠ ⟨_, ht⟩ → x ∈ C
  hPsrc : ∀ x ∈ P, x ≠ ⟨_, hs⟩ → x ≠ ⟨_, ht⟩ →
    (∃ t, 0 < t ∧ t < m ∧ x.val = slotVal n v₁ v₂ v₃ v₄ code' (seq t)) ∨
    (∃ t < m, x ∈ C \ sepFinset w n v₁ v₂ v₃ v₄ code' ∧
      ∃ hlt : seq t < w + 5, x ∈ Q' ⟨seq t, hlt⟩)

/-- Soundness of forgetting `S' \ S` via `projectPidVal`. -/
theorem realizesPid_projectPidVal {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code' code pid' : ℕ}
    {C : Finset (Fin n)} {cm : List Bool}
    (hdisjS : Disjoint C (sepFinset w n v₁ v₂ v₃ v₄ code))
    (hcm : ∀ u : Fin n, cm.getD u.val false = true ↔ u ∈ C)
    (hreal' : RealizesPid w n adj v₁ v₂ v₃ v₄ code' (C \ sepFinset w n v₁ v₂ v₃ v₄ code') pid')
    (hvalid : projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm = true) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code C (projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm) := by
  classical
  obtain ⟨hval', Q', hQ', hdisjQ'⟩ := hreal'
  obtain ⟨_, hv'⟩ := isValidPid_elim hval'
  rw [projectPidValid_eq_true_iff] at hvalid
  obtain ⟨_, hbound, hval_proj⟩ := hvalid
  have hf_lt : ∀ i < w + 5,
      (if isCanonSlot n v₁ v₂ v₃ v₄ code i then
        followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm else 0) < valBase w := by
    intro i hi
    by_cases hc : isCanonSlot n v₁ v₂ v₃ v₄ code i = true
    · simp only [hc, ↓reduceIte]
      rcases hbound i hi with hbad | hlt
      · rw [hc] at hbad; cases hbad
      · exact hlt
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      exact valBase_pos w
  set pid := projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm
  have hdig : ∀ i < w + 5, pSlotVal w pid i =
      if isCanonSlot n v₁ v₂ v₃ v₄ code i then
        followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm else 0 :=
    fun i hi ↦ pSlotVal_packProfile w hf_lt hi
  -- For each active canonical slot `i`, build a single bundled `ProjChain` witness.
  have hchain_i : ∀ (i : Fin (w + 5)), pSlotVal w pid i.val ≠ 0 →
      Nonempty (ProjChain w n adj v₁ v₂ v₃ v₄ code' code pid' pid C Q' i) := by
    intro i hi
    have hpi := hdig i.val i.isLt
    have hcanI : isCanonSlot n v₁ v₂ v₃ v₄ code i.val = true := by
      by_contra hnc
      have hF := Bool.eq_false_iff.mpr hnc
      rw [hF] at hpi; simp only [Bool.false_eq_true, ↓reduceIte] at hpi; exact hi hpi
    rw [hcanI] at hpi; simp only [↓reduceIte] at hpi
    have hfl_ne : followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i.val cm ≠ 0 := hpi ▸ hi
    have hfl_lt : followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i.val cm < valBase w := by
      rcases hbound i.val i.isLt with hbad | hlt
      · rw [hcanI] at hbad; cases hbad
      · exact hlt
    rw [followSlotVal_eq] at hfl_ne hfl_lt hpi
    dsimp only at hfl_ne hfl_lt hpi
    set i' := canonSlot w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i.val)
    have hi'_ne : i' ≠ w + 5 := fun h ↦ by simp [h] at hfl_ne
    have hinS' : inSep w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i.val) = true := by
      by_contra hnot
      exact hi'_ne (canonSlot_eq_of_not_inSep (Bool.eq_false_iff.mpr hnot))
    obtain ⟨hi'_lt, hi'_val, hi'_can⟩ := canonSlot_spec_of_inSep hinS'
    have hv0_ne : pSlotVal w pid' i' ≠ 0 := fun h ↦ by simp [hi'_ne, h] at hfl_ne
    set v₀ := pSlotVal w pid' i'
    set init := (((v₀ - 1) / 2, decide ((v₀ - 1) % 2 = 1)), (false, true))
    set res := (followStep w n v₁ v₂ v₃ v₄ code' code pid' i.val cm)^[w + 5] init
    have hres_ok : (res.2.2 && res.2.1) = true := by
      by_contra hno
      have hF := Bool.eq_false_iff.mpr hno
      simp only [hi'_ne, hv0_ne, ↓reduceIte, hF, Bool.false_eq_true] at hfl_lt
      omega
    have hres_2 : res.2 = (true, true) := by
      rcases h : res.2 with ⟨b1, b2⟩
      rw [h] at hres_ok
      simp only [Bool.and_eq_true] at hres_ok
      exact Prod.ext hres_ok.2 hres_ok.1
    have hpi_val : pSlotVal w pid i.val = 1 + 2 * res.1.1 + res.1.2.toNat := by
      simpa [hi'_ne, hv0_ne, hres_ok] using hpi
    obtain ⟨m', seq', pars', hm1', hm_le', hs0', hp0', hsteps', hin_end', hcan_end', hne_i',
      hpar_end'⟩ := followStep_extract_chain hres_2
    -- Prepend `i'` at index 0 to obtain the full chain of length `m := m'`.
    let seq : ℕ → ℕ := fun t ↦ if t = 0 then i' else seq' (t - 1)
    let pars : ℕ → Bool := fun t ↦ if t = 0 then false else pars' (t - 1)
    have hstep_full : ∀ t < m',
        pSlotVal w pid' (seq t) ≠ 0 ∧
        seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2 ∧
        pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid' (seq t) - 1) % 2 = 1)) := by
      intro t ht
      cases t with
      | zero =>
        refine ⟨hv0_ne, by simpa [seq] using hs0', by simpa [seq, pars] using hp0'⟩
      | succ t' =>
        have hst := hsteps' t' (by omega)
        simp only [seq, pars, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩
    have hseq_lt_can : ∀ t ≤ m',
        seq t < w + 5 ∧ isCanonSlot n v₁ v₂ v₃ v₄ code' (seq t) = true := by
      intro t ht
      cases t with
      | zero => exact ⟨hi'_lt, hi'_can⟩
      | succ t' =>
        have hst := hstep_full t' (by omega)
        have hprev_lt : seq t' < w + 5 := by
          clear hst
          induction t' with
          | zero => exact hi'_lt
          | succ s ihs =>
            have hs' := hstep_full s (by omega)
            rw [hs'.2.1]
            exact (hv' (seq s) (ihs (by omega)) hs'.1).2.1
        obtain ⟨_, hjlt, hcanJ, _, _⟩ := hv' (seq t') hprev_lt hst.1
        rw [hst.2.1]; exact ⟨hjlt, hcanJ⟩
    have hmid_notS : ∀ t, 0 < t → t < m' →
        inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) = false := by
      intro t ht0 htm
      have : t ≠ 0 := by omega
      simpa [seq, this] using (hsteps' (t - 1) (by omega)).1
    have hmid_cm : ∀ t, 0 < t → t < m' →
        cm.getD (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) false = true := by
      intro t ht0 htm
      have : t ≠ 0 := by omega
      simpa [seq, this] using (hsteps' (t - 1) (by omega)).2.1
    have hend_inS : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq m')) = true := by
      have hm0 : m' ≠ 0 := by omega
      simpa [seq, hm0] using hin_end'
    have hend_can : canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq m')) =
        res.1.1 := by
      have hm0 : m' ≠ 0 := by omega
      rw [show seq m' = seq' (m' - 1) by simp [seq, hm0]]
      exact hcan_end'
    have hseq_inj : ∀ a b, a ≤ m' → b ≤ m' → seq a = seq b → a = b := by
      have hwf : ∀ s a b, a + b = s → a ≤ m' → b ≤ m' → seq a = seq b → a = b := by
        intro s
        induction s using Nat.strongRecOn with
        | ind s ihs =>
          intro a b hab ha hb heq
          rcases a with _ | a
          · rcases b with _ | b
            · rfl
            · exfalso
              by_cases hbm : b + 1 = m'
              · rw [hbm] at heq
                have hval_eq : slotVal n v₁ v₂ v₃ v₄ code' (seq m') =
                    slotVal n v₁ v₂ v₃ v₄ code i.val := by
                  rw [← heq]; exact hi'_val
                have hci := canonSlot_eq_self_of_isCanon i.isLt hcanI
                rw [← hend_can, hval_eq, hci] at hne_i'
                exact hne_i' rfl
              · have hnot := hmid_notS (b + 1) (by omega) (by omega)
                rw [← heq] at hnot
                have hin : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq 0)) =
                    true := by
                  rw [show seq 0 = i' from rfl, hi'_val]
                  exact inSep_eq_true_iff.mpr ⟨i.val, i.isLt, rfl⟩
                rw [hin] at hnot; cases hnot
          · rcases b with _ | b
            · exfalso
              by_cases ham : a + 1 = m'
              · rw [ham] at heq
                have hval_eq : slotVal n v₁ v₂ v₃ v₄ code' (seq m') =
                    slotVal n v₁ v₂ v₃ v₄ code i.val := by
                  rw [heq]; exact hi'_val
                have hci := canonSlot_eq_self_of_isCanon i.isLt hcanI
                rw [← hend_can, hval_eq, hci] at hne_i'
                exact hne_i' rfl
              · have hnot := hmid_notS (a + 1) (by omega) (by omega)
                rw [heq] at hnot
                have hin : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq 0)) =
                    true := by
                  rw [show seq 0 = i' from rfl, hi'_val]
                  exact inSep_eq_true_iff.mpr ⟨i.val, i.isLt, rfl⟩
                rw [hin] at hnot; cases hnot
            · have ha_st := hstep_full a (by omega)
              have hb_st := hstep_full b (by omega)
              have hprev_eq : seq a = seq b := by
                have hinj' := (hv' (seq a) (hseq_lt_can a (by omega)).1 ha_st.1).2.2.2.2
                exact (hinj' (seq b) (hseq_lt_can b (by omega)).1 hb_st.1
                  (hb_st.2.1.symm.trans (heq.symm.trans ha_st.2.1))).symm
              exact congrArg Nat.succ
                (ihs (a + b) (by omega) a b rfl (by omega) (by omega) hprev_eq)
      exact fun a b ↦ hwf (a + b) a b rfl
    have hmid_inC : ∀ t, 0 < t → t < m' →
        ∃ ht : slotVal n v₁ v₂ v₃ v₄ code' (seq t) < n, (⟨_, ht⟩ : Fin n) ∈ C := by
      intro t ht0 htm
      have hst := hstep_full t (by omega)
      obtain ⟨hlt, _, _, _, _⟩ := hQ' ⟨seq t, (hseq_lt_can t (by omega)).1⟩ hst.1
      exact ⟨hlt, (hcm ⟨_, hlt⟩).mp (hmid_cm t ht0 htm)⟩
    obtain ⟨hs', ht', P, hP, hPpar, hPint, hPsrc⟩ :=
      concat_chain_dipath Q' hQ' hdisjQ' m' hm1' seq pars
        (fun t ht ↦ (hseq_lt_can t ht).1) (fun t ht ↦ (hseq_lt_can t ht).2) hseq_inj hstep_full
        rfl hmid_inC
    have hdiv_eq : (pSlotVal w pid i.val - 1) / 2 = res.1.1 := by
      rw [hpi_val]; cases res.1.2 <;> simp; omega
    have hmod_eq : decide ((pSlotVal w pid i.val - 1) % 2 = 1) = res.1.2 := by
      rw [hpi_val]; cases res.1.2 <;> simp
    have hs_eq : slotVal n v₁ v₂ v₃ v₄ code' (seq 0) = slotVal n v₁ v₂ v₃ v₄ code i.val := hi'_val
    have ht_eq : slotVal n v₁ v₂ v₃ v₄ code' (seq m') =
        slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) := by
      rw [hdiv_eq, ← hend_can]
      exact (canonSlot_spec_of_inSep hend_inS).2.1.symm
    have hpars_end : pars m' = res.1.2 := by
      have hm0 : m' ≠ 0 := by omega
      rw [show pars m' = pars' (m' - 1) by simp [pars, hm0]]
      exact hpar_end'
    refine ⟨⟨m', seq, hs_eq ▸ hs', ht_eq ▸ ht', P, hm1', hm_le', hs_eq, hseq_lt_can,
      fun t ht ↦ ⟨(hstep_full t ht).1, (hstep_full t ht).2.1⟩, hmid_notS, ?_, ?_, ?_, ?_⟩⟩
    · convert hP using 1 <;> exact Fin.ext (by simp [hs_eq, ht_eq])
    · rw [hPpar, hpars_end, hmod_eq]
    · intro x hx hxs hxt
      exact hPint x hx (fun h ↦ hxs (Fin.ext (by simpa [hs_eq] using congrArg Fin.val h)))
        (fun h ↦ hxt (Fin.ext (by simpa [ht_eq] using congrArg Fin.val h)))
    · intro x hx hxs hxt
      rcases hPsrc x hx (fun h ↦ hxs (Fin.ext (by simpa [hs_eq] using congrArg Fin.val h)))
          (fun h ↦ hxt (Fin.ext (by simpa [ht_eq] using congrArg Fin.val h))) with
        h1 | ⟨t, htm, hxCS, hxQ⟩
      · exact Or.inl h1
      · exact Or.inr ⟨t, htm, hxCS, (hseq_lt_can t (by omega)).1, hxQ⟩
  -- Assemble chosen witness paths `Q i` via single `Classical.choice` per active slot.
  let Q : Fin (w + 5) → List (Fin n) := fun i ↦
    if h : pSlotVal w pid i.val ≠ 0 then (Classical.choice (hchain_i i h)).P else []
  refine ⟨hval_proj, Q, ?_, ?_⟩
  · intro i hi
    let c := Classical.choice (hchain_i i hi)
    have hQi : Q i = c.P := by simp [Q, hi, c]
    exact ⟨c.hs, c.ht, hQi ▸ c.hP, hQi ▸ c.hPpar, fun x hx hxs hxt ↦ c.hPint x (hQi ▸ hx) hxs hxt⟩
  · intro i₁ i₂ hne h1 h2 x hxC hx1 hx2
    let c₁ := Classical.choice (hchain_i i₁ h1)
    let c₂ := Classical.choice (hchain_i i₂ h2)
    have hx1' : x ∈ c₁.P := by simpa [Q, h1, c₁] using hx1
    have hx2' : x ∈ c₂.P := by simpa [Q, h2, c₂] using hx2
    have hnotS : ∀ k < w + 5, ∀ hk : slotVal n v₁ v₂ v₃ v₄ code k < n, x ≠ ⟨_, hk⟩ := by
      intro k hk _ heq
      have hmS : x ∈ sepFinset w n v₁ v₂ v₃ v₄ code := by
        rw [heq]; simp only [mem_sepFinset_iff,
          inSep_eq_true_iff]
        exact ⟨k, hk, rfl⟩
      exact Finset.disjoint_left.mp hdisjS hxC hmS
    obtain ⟨_, hv_proj⟩ := isValidPid_elim hval_proj
    have hj1lt := (hv_proj i₁.val i₁.isLt h1).2.1
    have hj2lt := (hv_proj i₂.val i₂.isLt h2).2.1
    have hsrc₁ := c₁.hPsrc x hx1' (hnotS i₁.val i₁.isLt c₁.hs) (hnotS _ hj1lt c₁.ht)
    have hsrc₂ := c₂.hPsrc x hx2' (hnotS i₂.val i₂.isLt c₂.hs) (hnotS _ hj2lt c₂.ht)
    -- Both sources force a shared index `c₁.seq t₁ = c₂.seq t₂` with `t₁ < c₁.m` and `t₂ < c₂.m`.
    have hshared : ∃ t₁ t₂, t₁ < c₁.m ∧ t₂ < c₂.m ∧ c₁.seq t₁ = c₂.seq t₂ := by
      rcases hsrc₁ with ⟨t₁, _, ht1m, hxv1⟩ | ⟨t₁, ht1m, hxCS1, hlt1, hxQ1⟩
      · rcases hsrc₂ with ⟨t₂, _, ht2m, hxv2⟩ | ⟨_, _, hxCS2, _, _⟩
        · have heq := slotVal_inj_of_isCanon (c₁.hseq_lt_can t₁ (by omega)).2
            (c₂.hseq_lt_can t₂ (by omega)).2 (hxv1.symm.trans hxv2)
          exact ⟨t₁, t₂, ht1m, ht2m, heq⟩
        · exfalso
          have hxS' : x ∈ sepFinset w n v₁ v₂ v₃ v₄ code' := by
            simp only [mem_sepFinset_iff, inSep_eq_true_iff]
            exact ⟨c₁.seq t₁, (c₁.hseq_lt_can t₁ (by omega)).1, hxv1.symm⟩
          exact (Finset.mem_sdiff.mp hxCS2).2 hxS'
      · rcases hsrc₂ with ⟨t₂, _, _, hxv2⟩ | ⟨t₂, ht2m, _, hlt2, hxQ2⟩
        · exfalso
          have hxS' : x ∈ sepFinset w n v₁ v₂ v₃ v₄ code' := by
            simp only [mem_sepFinset_iff, inSep_eq_true_iff]
            exact ⟨c₂.seq t₂, (c₂.hseq_lt_can t₂ (by omega)).1, hxv2.symm⟩
          exact (Finset.mem_sdiff.mp hxCS1).2 hxS'
        · by_contra hno
          have hne_s : (⟨c₁.seq t₁, hlt1⟩ : Fin (w + 5)) ≠ ⟨c₂.seq t₂, hlt2⟩ := fun heq ↦
            hno ⟨t₁, t₂, ht1m, ht2m, congrArg Fin.val heq⟩
          exact hdisjQ' _ _ hne_s (c₁.hstep t₁ ht1m).1 (c₂.hstep t₂ ht2m).1
            x hxCS1 hxQ1 hxQ2
    -- Walk backwards by target-injectivity of `pid'` to derive a contradiction!
    have hback : ∀ s t₁ t₂,
        t₁ + t₂ = s → t₁ < c₁.m → t₂ < c₂.m → c₁.seq t₁ = c₂.seq t₂ → False := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ihs =>
        intro t₁ t₂ hsum ht1 ht2 heq
        rcases t₁ with _ | t₁
        · rcases t₂ with _ | t₂
          · have hveq : slotVal n v₁ v₂ v₃ v₄ code i₁.val = slotVal n v₁ v₂ v₃ v₄ code i₂.val := by
              rw [← c₁.hs0_eq, ← c₂.hs0_eq, heq]
            have hcan1 := (hv_proj i₁.val i₁.isLt h1).1
            have hcan2 := (hv_proj i₂.val i₂.isLt h2).1
            exact hne (Fin.ext (slotVal_inj_of_isCanon hcan1 hcan2 hveq))
          · have hnot := c₂.hmid_notS (t₂ + 1) (by omega) ht2
            rw [← heq, c₁.hs0_eq] at hnot
            have hin : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code i₁.val) = true :=
              inSep_eq_true_iff.mpr ⟨i₁.val, i₁.isLt, rfl⟩
            rw [hin] at hnot; cases hnot
        · rcases t₂ with _ | t₂
          · have hnot := c₁.hmid_notS (t₁ + 1) (by omega) ht1
            rw [heq, c₂.hs0_eq] at hnot
            have hin : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code i₂.val) = true :=
              inSep_eq_true_iff.mpr ⟨i₂.val, i₂.isLt, rfl⟩
            rw [hin] at hnot; cases hnot
          · have h1st := c₁.hstep t₁ (by omega)
            have h2st := c₂.hstep t₂ (by omega)
            have hinj' := (hv' (c₁.seq t₁) (c₁.hseq_lt_can t₁ (by omega)).1 h1st.1).2.2.2.2
            have hpeq : c₁.seq t₁ = c₂.seq t₂ :=
              (hinj' (c₂.seq t₂) (c₂.hseq_lt_can t₂ (by omega)).1 h2st.1
                (h2st.2.symm.trans (heq.symm.trans h1st.2))).symm
            exact ihs (t₁ + t₂) (by omega) t₁ t₂ rfl (by omega) (by omega) hpeq
    obtain ⟨t₁, t₂, ht1, ht2, heq⟩ := hshared
    exact hback (t₁ + t₂) t₁ t₂ rfl ht1 ht2 heq

/-- Soundness invariant on a DP table `table`: every set bit `(code, r, pid)` is realized on
`(code, compFinset code r)`. -/
@[expose] def TableSound (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) (table : List Bool) : Prop :=
  ∀ code < n ^ (w + 1), ∀ r < n, ∀ pid < profileCard w,
    table.getD ((code * n + r) * profileCard w + pid) false = true →
    RealizesPid w n adj v₁ v₂ v₃ v₄ code (compFinset w n adj v₁ v₂ v₃ v₄ code r) pid

theorem tableSound_initTable {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n) :
    TableSound w n adj v₁ v₂ v₃ v₄ (initTable w n adj v₁ v₂ v₃ v₄) := by
  intro code hcode r hr pid hpid hbit
  have hpc : 0 < profileCard w := pow_pos (valBase_pos w) _
  have hn : 0 < n := by omega
  have hidx : (code * n + r) * profileCard w + pid < n ^ (w + 1) * n * profileCard w := by
    have hcell : code * n + r < n ^ (w + 1) * n := by
      calc code * n + r < code * n + n := Nat.add_lt_add_left hr _
        _ = (code + 1) * n := by ring
        _ ≤ n ^ (w + 1) * n := Nat.mul_le_mul_right n hcode
    calc (code * n + r) * profileCard w + pid
        < (code * n + r) * profileCard w + profileCard w := Nat.add_lt_add_left hpid _
      _ = (code * n + r + 1) * profileCard w := by ring
      _ ≤ n ^ (w + 1) * n * profileCard w := Nat.mul_le_mul_right _ hcell
  have hdiv : ((code * n + r) * profileCard w + pid) / (n * profileCard w) = code := by
    have hpos : 0 < n * profileCard w := Nat.mul_pos hn hpc
    have hrearr : (code * n + r) * profileCard w + pid =
        (r * profileCard w + pid) + code * (n * profileCard w) := by ring
    have hrem : r * profileCard w + pid < n * profileCard w := by
      calc r * profileCard w + pid < r * profileCard w + profileCard w := Nat.add_lt_add_left hpid _
        _ = (r + 1) * profileCard w := by ring
        _ ≤ n * profileCard w := Nat.mul_le_mul_right _ hr
    rw [hrearr, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hmod : ((code * n + r) * profileCard w + pid) % profileCard w = pid := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpid]
  rw [initTable_getD_eq_true_iff hcode hr hpid] at hbit
  exact realizesPid_of_isBasePid hv₁ hv₂ hv₃ hv₄
    (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r) hbit

/-- Soundness of `combineChildren`: every bit set in `combineChildren` is realized on
`(code', C \ sepFinset code')`. -/
theorem realizesPid_of_combineChildren {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r code' : ℕ} {table : List Bool}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (hsound : TableSound w n adj v₁ v₂ v₃ v₄ table) (hcode' : code' < n ^ (w + 1))
    (hvalid : validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true) :
    ∀ pid < profileCard w,
      (combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table).getD pid false = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code'
        (compFinset w n adj v₁ v₂ v₃ v₄ code r \ sepFinset w n v₁ v₂ v₃ v₄ code') pid := by
  let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
  let S' := sepFinset w n v₁ v₂ v₃ v₄ code'
  let region (m : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter fun u : Fin n ↦
      u.val < m ∧ cm.getD u.val false = true ∧
        isMinCompRep w n adj v₁ v₂ v₃ v₄ code' u.val = true).biUnion
      fun u ↦ compFinset w n adj v₁ v₂ v₃ v₄ code' u.val
  have hreg_sub : ∀ m, region m ⊆ compFinset w n adj v₁ v₂ v₃ v₄ code r \ S' := by
    intro m x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact compFinset_subset_of_validChildSep hvalid u.isLt hu.2.1 hxu
  have hfold : ∀ m ≤ n, ∀ pid < profileCard w,
      ((List.range m).foldl
        (fun acc r' ↦
          if cm.getD r' false && isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r' then
            mergeMasks w acc (tableRow w n table code' r')
          else acc)
        (baseMask w n adj v₁ v₂ v₃ v₄ code')).getD pid false = true →
        RealizesPid w n adj v₁ v₂ v₃ v₄ code' (region m) pid := by
    intro m
    induction m with
    | zero =>
      intro _ pid hpid hm
      simp only [List.range_zero, List.foldl_nil, baseMask_getD_eq_true_iff] at hm
      exact realizesPid_of_isBasePid hv₁ hv₂ hv₃ hv₄
        (Finset.disjoint_of_subset_left (hreg_sub 0) Finset.sdiff_disjoint) hm.2
    | succ m ih =>
      intro hm_le pid hpid hbit
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hbit
      have hreg_disjS' : Disjoint (region (m + 1)) S' :=
        Finset.disjoint_of_subset_left (hreg_sub (m + 1)) Finset.sdiff_disjoint
      by_cases hcond : (cm.getD m false && isMinCompRep w n adj v₁ v₂ v₃ v₄ code' m) = true
      · simp only [hcond, ↓reduceIte] at hbit
        simp only [Bool.and_eq_true] at hcond
        have hreg_eq : region (m + 1) = region m ∪ compFinset w n adj v₁ v₂ v₃ v₄ code' m := by
          ext x
          simp only [region, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]
          constructor
          · rintro ⟨u, ⟨hum, hucm, humin⟩, hxu⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
            · exact Or.inl ⟨u, ⟨hlt, hucm, humin⟩, hxu⟩
            · exact Or.inr (heq ▸ hxu)
          · rintro (⟨u, ⟨hlt, hucm, humin⟩, hxu⟩ | hxm)
            · exact ⟨u, ⟨Nat.lt_succ_of_lt hlt, hucm, humin⟩, hxu⟩
            · exact ⟨⟨m, hm_le⟩, ⟨Nat.lt_succ_self m, hcond.1, hcond.2⟩, hxm⟩
        have hdisj_new : Disjoint (region m) (compFinset w n adj v₁ v₂ v₃ v₄ code' m) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_biUnion] at hx1
          obtain ⟨u, hu, hxu⟩ := hx1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : u ≠ ⟨m, hm_le⟩ := fun h ↦ by
            have hval : u.val = m := congrArg Fin.val h
            omega
          exact Finset.disjoint_left.mp
            (compFinset_disjoint_of_ne_minRep hu.2.2 hcond.2 hne) hxu hx2
        rw [hreg_eq] at hreg_disjS' ⊢
        refine realizesPid_of_mergeMasks hdisj_new hreg_disjS' (ih (by omega))
          (fun pid' hpid' hrow ↦ ?_) hpid hbit
        rw [tableRow_getD_eq_true_iff] at hrow
        exact hsound code' hcode' m hm_le pid' hpid' hrow.2
      · have hF := Bool.eq_false_iff.mpr hcond
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hbit
        have hsub : region m ⊆ region (m + 1) := by
          intro x hx
          rw [Finset.mem_biUnion] at hx ⊢
          obtain ⟨u, hu, hxu⟩ := hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨u, ⟨Nat.lt_succ_of_lt hu.1, hu.2.1, hu.2.2⟩, hxu⟩
        exact realizesPid_mono hsub hreg_disjS' (ih (by omega) pid hpid hbit)
  intro pid hpid hbit
  exact realizesPid_mono (hreg_sub n) Finset.sdiff_disjoint (hfold n le_rfl pid hpid hbit)

/-- `stepTable` preserves `TableSound` unconditionally! -/
theorem tableSound_stepTable {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ} {table : List Bool}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (hsound : TableSound w n adj v₁ v₂ v₃ v₄ table) :
    TableSound w n adj v₁ v₂ v₃ v₄ (stepTable w n adj v₁ v₂ v₃ v₄ table) := by
  intro code hcode r hr pid hpid hbit
  have hpc : 0 < profileCard w := pow_pos (valBase_pos w) _
  have hn : 0 < n := by omega
  have hcell : code * n + r < n ^ (w + 1) * n := by
    calc code * n + r < code * n + n := Nat.add_lt_add_left hr _
      _ = (code + 1) * n := by ring
      _ ≤ n ^ (w + 1) * n := Nat.mul_le_mul_right n hcode
  have hidx : (code * n + r) * profileCard w + pid < n ^ (w + 1) * n * profileCard w := by
    calc (code * n + r) * profileCard w + pid
        < (code * n + r) * profileCard w + profileCard w := Nat.add_lt_add_left hpid _
      _ = (code * n + r + 1) * profileCard w := by ring
      _ ≤ n ^ (w + 1) * n * profileCard w := Nat.mul_le_mul_right _ hcell
  have hdiv_pc : ((code * n + r) * profileCard w + pid) / profileCard w = code * n + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpc, Nat.div_eq_of_lt hpid, Nat.zero_add]
  have hdiv_n : (code * n + r) / n = code := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod_n : (code * n + r) % n = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hmod_pc : ((code * n + r) * profileCard w + pid) % profileCard w = pid := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpid]
  rw [stepTable_getD_eq_true_iff hcode hr hpid] at hbit
  -- Prove soundness of `stepRow` by induction on the fold over `code' < n ^ (w + 1)`.
  let C := compFinset w n adj v₁ v₂ v₃ v₄ code r
  have hdisjS : Disjoint C (sepFinset w n v₁ v₂ v₃ v₄ code) :=
    compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r
  have hcm : ∀ u : Fin n, (compMask w n adj v₁ v₂ v₃ v₄ code r).getD u.val false = true ↔ u ∈ C :=
    fun u ↦ mem_compFinset_iff.symm
  let bm := baseMask w n adj v₁ v₂ v₃ v₄ code
  let cur := tableRow w n table code r
  have hfold : ∀ m ≤ n ^ (w + 1), ∀ p < profileCard w,
      ((List.range m).foldl
        (fun acc code' ↦
          if validChildSep w n adj v₁ v₂ v₃ v₄ code r code' then
            let combined := combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table
            let proj := projectMask w n v₁ v₂ v₃ v₄ code' code
              (compMask w n adj v₁ v₂ v₃ v₄ code r) combined
            let merged := mergeMasks w bm proj
            (List.range (profileCard w)).map fun p ↦ acc.getD p false || merged.getD p false
          else acc)
        ((List.range (profileCard w)).map fun p ↦ cur.getD p false || bm.getD p false)).getD
          p false = true →
        RealizesPid w n adj v₁ v₂ v₃ v₄ code C p := by
    intro m
    induction m with
    | zero =>
      intro _ p hp hb
      simp only [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hp, Option.map_some, Option.getD_some, Bool.or_eq_true] at hb
      rcases hb with hcur | hbm
      · rw [← List.getD_eq_getElem?_getD, tableRow_getD_eq_true_iff] at hcur
        exact hsound code hcode r hr p hp hcur.2
      · rw [← List.getD_eq_getElem?_getD, baseMask_getD_eq_true_iff] at hbm
        exact realizesPid_of_isBasePid hv₁ hv₂ hv₃ hv₄ hdisjS hbm.2
    | succ m ihm =>
      intro hm p hp hb
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hb
      by_cases hvc : validChildSep w n adj v₁ v₂ v₃ v₄ code r m = true
      · simp only [hvc, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hp, Option.map_some, Option.getD_some, Bool.or_eq_true] at hb
        rcases hb with hprev | hmerged
        · exact ihm (by omega) p hp (by simpa [List.getD_eq_getElem?_getD] using hprev)
        · have hdisj_empty : Disjoint (∅ : Finset (Fin n)) C := Finset.disjoint_empty_left C
          have hunion : (∅ : Finset (Fin n)) ∪ C = C := Finset.empty_union C
          have hreal := realizesPid_of_mergeMasks hdisj_empty (by simpa [hunion] using hdisjS)
            (m₁ := bm)
            (m₂ := projectMask w n v₁ v₂ v₃ v₄ m code (compMask w n adj v₁ v₂ v₃ v₄ code r)
              (combineChildren w n adj v₁ v₂ v₃ v₄ code r m table))
            (fun p1 hp1 hb1 ↦ by
              rw [baseMask_getD_eq_true_iff] at hb1
              exact realizesPid_empty_of_isBasePid hv₁ hv₂ hv₃ hv₄ hb1.2)
            (fun p2 hp2 hb2 ↦ by
              rw [projectMask_getD_eq_true_iff] at hb2
              obtain ⟨_, pid', hpid', hcomb, hpv, rfl⟩ := hb2
              have hreal' := realizesPid_of_combineChildren hv₁ hv₂ hv₃ hv₄ hsound hm hvc pid'
                hpid' hcomb
              exact realizesPid_projectPidVal hdisjS hcm hreal' hpv)
            hp (by simpa [List.getD_eq_getElem?_getD] using hmerged)
          simpa [hunion] using hreal
      · have hF := Bool.eq_false_iff.mpr hvc
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hb
        exact ihm (by omega) p hp hb
  exact hfold (n ^ (w + 1)) le_rfl pid hpid
    (by simpa [stepRow_eq_foldl, List.getD_eq_getElem?_getD] using hbit)

/-- Soundness of `finalTable`: every bit set after `n` rounds is realized. -/
theorem tableSound_finalTable {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n) :
    TableSound w n adj v₁ v₂ v₃ v₄ (finalTable w n adj v₁ v₂ v₃ v₄) := by
  have hiter : ∀ k, TableSound w n adj v₁ v₂ v₃ v₄
      ((stepTable w n adj v₁ v₂ v₃ v₄)^[k] (initTable w n adj v₁ v₂ v₃ v₄)) := by
    intro k
    induction k with
    | zero => exact tableSound_initTable hv₁ hv₂ hv₃ hv₄
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact tableSound_stepTable hv₁ hv₂ hv₃ hv₄ ih
  exact hiter n

/-- Soundness of `rootMask`: every bit set in `rootMask` is realized on
`(code, Finset.univ \ sepFinset)`. -/
theorem realizesPid_of_rootMask {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {table : List Bool} (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (hsound : TableSound w n adj v₁ v₂ v₃ v₄ table) (hcode : code < n ^ (w + 1)) :
    ∀ pid < profileCard w,
      (rootMask w n adj v₁ v₂ v₃ v₄ code table).getD pid false = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code (Finset.univ \ sepFinset w n v₁ v₂ v₃ v₄ code) pid := by
  let S := sepFinset w n v₁ v₂ v₃ v₄ code
  let region (m : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter fun u : Fin n ↦
      u.val < m ∧ isMinCompRep w n adj v₁ v₂ v₃ v₄ code u.val = true).biUnion
      fun u ↦ compFinset w n adj v₁ v₂ v₃ v₄ code u.val
  have hreg_disjS : ∀ m, Disjoint (region m) S := by
    intro m
    rw [Finset.disjoint_left]
    intro x hx hxS
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, _, hxu⟩ := hx
    exact Finset.disjoint_left.mp (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code u.val)
      hxu hxS
  have hreg_sub : ∀ m, region m ⊆ Finset.univ \ S := fun m x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp (hreg_disjS m) hx⟩
  have hfold : ∀ m ≤ n, ∀ pid < profileCard w,
      ((List.range m).foldl
        (fun acc r' ↦
          if isMinCompRep w n adj v₁ v₂ v₃ v₄ code r' then
            mergeMasks w acc (tableRow w n table code r')
          else acc)
        (baseMask w n adj v₁ v₂ v₃ v₄ code)).getD pid false = true →
        RealizesPid w n adj v₁ v₂ v₃ v₄ code (region m) pid := by
    intro m
    induction m with
    | zero =>
      intro _ pid hpid hb
      simp only [List.range_zero, List.foldl_nil, baseMask_getD_eq_true_iff] at hb
      exact realizesPid_of_isBasePid hv₁ hv₂ hv₃ hv₄ (hreg_disjS 0) hb.2
    | succ m ih =>
      intro hm pid hpid hb
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hb
      by_cases hmin : isMinCompRep w n adj v₁ v₂ v₃ v₄ code m = true
      · simp only [hmin, ↓reduceIte] at hb
        have hreg_eq : region (m + 1) = region m ∪ compFinset w n adj v₁ v₂ v₃ v₄ code m := by
          ext x
          simp only [region, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]
          constructor
          · rintro ⟨u, ⟨hum, humin⟩, hxu⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | heq
            · exact Or.inl ⟨u, ⟨hlt, humin⟩, hxu⟩
            · exact Or.inr (heq ▸ hxu)
          · rintro (⟨u, ⟨hlt, humin⟩, hxu⟩ | hxm)
            · exact ⟨u, ⟨Nat.lt_succ_of_lt hlt, humin⟩, hxu⟩
            · exact ⟨⟨m, hm⟩, ⟨Nat.lt_succ_self m, hmin⟩, hxm⟩
        have hdisj_new : Disjoint (region m) (compFinset w n adj v₁ v₂ v₃ v₄ code m) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_biUnion] at hx1
          obtain ⟨u, hu, hxu⟩ := hx1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : u ≠ ⟨m, hm⟩ := fun h ↦ by
            have hval : u.val = m := congrArg Fin.val h
            omega
          exact Finset.disjoint_left.mp
            (compFinset_disjoint_of_ne_minRep hu.2 hmin hne) hxu hx2
        have hdisj_u := hreg_disjS (m + 1)
        rw [hreg_eq] at hdisj_u ⊢
        refine realizesPid_of_mergeMasks hdisj_new hdisj_u (ih (by omega))
          (fun pid' hpid' hrow ↦ ?_) hpid hb
        rw [tableRow_getD_eq_true_iff] at hrow
        exact hsound code hcode m hm pid' hpid' hrow.2
      · have hF := Bool.eq_false_iff.mpr hmin
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hb
        have hsub : region m ⊆ region (m + 1) := by
          intro x hx
          rw [Finset.mem_biUnion] at hx ⊢
          obtain ⟨u, hu, hxu⟩ := hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨u, ⟨Nat.lt_succ_of_lt hu.1, hu.2⟩, hxu⟩
        exact realizesPid_mono hsub (hreg_disjS (m + 1)) (ih (by omega) pid hpid hb)
  intro pid hpid hb
  exact realizesPid_mono (hreg_sub n) Finset.sdiff_disjoint (hfold n le_rfl pid hpid hb)

/-- Helper: trace `acceptStep` iterations into an explicit slot walk `i₁ → ... → i₄` hitting `i₂`
strictly before `i₃`. -/
private theorem acceptStep_extract_walk {w pid i₁ i₂ i₃ i₄ : ℕ} {p : Bool}
    (hacc : let init := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
      let res := (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5] init
      (res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)) = true) :
    ∃ (m : ℕ) (seq : ℕ → ℕ) (pars : ℕ → Bool) (a b : ℕ),
      1 ≤ m ∧ m ≤ w + 5 ∧
      seq 0 = i₁ ∧ seq m = i₄ ∧ pars 0 = false ∧ pars m = p ∧
      a < b ∧ b ≤ m ∧ seq a = i₂ ∧ seq b = i₃ ∧
      (∀ t < m, pSlotVal w pid (seq t) ≠ 0 ∧
        seq (t + 1) = (pSlotVal w pid (seq t) - 1) / 2 ∧
        pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid (seq t) - 1) % 2 = 1)) ∧
        seq (t + 1) ≠ i₁) := by
  let f := acceptStep w pid i₁ i₂ i₃ i₄
  have hf_fixed : ∀ st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool),
      (!st.2.2 || st.2.1) = true → ∀ r, f^[r] st = st := by
    intro st hst r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply]
      have h1 : f st = st := acceptStep_of_done_or_not_ok hst
      rw [h1, ihr]
  have haux : ∀ r (cur : ℕ) (par s2 s3 : Bool),
      (let res := f^[r] (((cur, par), (s2, s3)), (false, true))
       res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)) = true →
      ∃ (m : ℕ) (seq : ℕ → ℕ) (pars : ℕ → Bool),
        1 ≤ m ∧ m ≤ r ∧
        seq 0 = cur ∧ seq m = i₄ ∧ pars 0 = par ∧ pars m = p ∧
        (∀ t < m, pSlotVal w pid (seq t) ≠ 0 ∧
          seq (t + 1) = (pSlotVal w pid (seq t) - 1) / 2 ∧
          pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid (seq t) - 1) % 2 = 1)) ∧
          seq (t + 1) ≠ i₁) ∧
        (s3 = true ∨
          (s2 = true ∧ ∃ b, 1 ≤ b ∧ b ≤ m ∧ seq b = i₃) ∨
          (∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ m ∧ seq a = i₂ ∧ seq b = i₃)) := by
    intro r
    induction r with
    | zero =>
      intro cur par s2 s3 h
      simp at h
    | succ r ih =>
      intro cur par s2 s3 h
      dsimp only at h
      rw [Function.iterate_succ_apply] at h
      have hst : f (((cur, par), (s2, s3)), (false, true)) =
          let v := pSlotVal w pid cur
          if v = 0 then (((0, false), (false, false)), (true, false))
          else
            let nxt := (v - 1) / 2
            let q := decide ((v - 1) % 2 = 1)
            let par' := xor par q
            let s2' := s2 || decide (nxt = i₂)
            let s3' := s3 || (s2 && decide (nxt = i₃))
            let ok' := decide (nxt ≠ i₁) && (s2 || decide (nxt ≠ i₃))
            let r4' := decide (nxt = i₄)
            (((nxt, par'), (s2', s3')), (r4', ok')) := by
        simpa [f] using acceptStep_active w pid i₁ i₂ i₃ i₄ cur par s2 s3
      rw [hst] at h
      dsimp only at h
      by_cases hv0 : pSlotVal w pid cur = 0
      · simp only [hv0, ↓reduceIte] at h
        rw [hf_fixed _ (by decide) r] at h
        simp at h
      · simp only [hv0, ↓reduceIte] at h
        set nxt := (pSlotVal w pid cur - 1) / 2
        set q := decide ((pSlotVal w pid cur - 1) % 2 = 1)
        set par' := xor par q
        set s2' := s2 || decide (nxt = i₂)
        set s3' := s3 || (s2 && decide (nxt = i₃))
        set ok' := decide (nxt ≠ i₁) && (s2 || decide (nxt ≠ i₃))
        set r4' := decide (nxt = i₄)
        by_cases hok : ok' = true
        · have hne1 : nxt ≠ i₁ := by
            simp only [ok', Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
          by_cases hr4 : r4' = true
          · rw [hok, hr4] at h
            rw [hf_fixed _ (by simp) r] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hnxt4 : nxt = i₄ := by simpa [r4'] using hr4
            refine ⟨1, fun t ↦ if t = 0 then cur else nxt, fun t ↦ if t = 0 then par else par',
              le_rfl, Nat.succ_pos r, rfl, hnxt4, rfl, h.2, fun t ht ↦ ?_, ?_⟩
            · have ht0 : t = 0 := by omega
              subst ht0
              exact ⟨hv0, rfl, rfl, hne1⟩
            · have hs3' : s3' = true := h.1.2
              simp only [s3', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs3'
              rcases hs3' with h3 | ⟨h2, h3eq⟩
              · exact Or.inl h3
              · exact Or.inr (Or.inl ⟨h2, 1, le_rfl, le_rfl, h3eq⟩)
          · have hr4F : r4' = false := Bool.eq_false_iff.mpr hr4
            rw [hok, hr4F] at h
            obtain ⟨m', seq', pars', hm1, hmr, hs0, hsm, hp0, hpm, hsteps, hord⟩ :=
              ih nxt par' s2' s3' h
            refine ⟨m' + 1, fun t ↦ if t = 0 then cur else seq' (t - 1),
              fun t ↦ if t = 0 then par else pars' (t - 1),
              by omega, by omega, rfl, by simpa using hsm, rfl, by simpa using hpm, ?_, ?_⟩
            · intro t ht
              cases t with
              | zero => exact ⟨hv0, by simpa using hs0, by simpa using hp0,
                  by simpa [hs0] using hne1⟩
              | succ t' => simpa using hsteps t' (by omega)
            · rcases hord with hs3' | ⟨hs2', b, hb1, hbm, hsb⟩ | ⟨a, b, ha1, hab, hbm, hsa, hsb⟩
              · simp only [s3', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs3'
                rcases hs3' with h3 | ⟨h2, h3eq⟩
                · exact Or.inl h3
                · exact Or.inr (Or.inl ⟨h2, 1, le_rfl, by omega, by simpa [hs0] using h3eq⟩)
              · simp only [s2', Bool.or_eq_true, decide_eq_true_eq] at hs2'
                rcases hs2' with h2 | h2eq
                · exact Or.inr (Or.inl ⟨h2, b + 1, by omega, by omega, by simpa using hsb⟩)
                · exact Or.inr (Or.inr ⟨1, b + 1, le_rfl, by omega, by omega,
                    by simpa [hs0] using h2eq, by simpa using hsb⟩)
              · exact Or.inr (Or.inr ⟨a + 1, b + 1, by omega, by omega, by omega,
                  by simpa using hsa, by simpa using hsb⟩)
        · have hokF : ok' = false := Bool.eq_false_iff.mpr hok
          rw [hokF] at h
          rw [hf_fixed _ (by simp) r] at h
          simp at h
  dsimp only at hacc
  by_cases h13 : i₁ = i₃
  · simp only [h13, ne_eq, not_true_eq_false, decide_false] at hacc
    have hfix := hf_fixed (((i₃, false), (decide (i₃ = i₂), false)), (false, false))
      (by simp) (w + 5)
    simp only [f, h13] at hfix
    rw [hfix] at hacc
    simp at hacc
  · simp only [h13, ne_eq, not_false_eq_true, decide_true] at hacc
    obtain ⟨m, seq, pars, hm1, hmw, hs0, hsm, hp0, hpm, hsteps, hord⟩ :=
      haux (w + 5) i₁ false (decide (i₁ = i₂)) false hacc
    rcases hord with hbad | ⟨hs2, b, hb1, hbm, hsb⟩ | ⟨a, b, ha1, hab, hbm, hsa, hsb⟩
    · cases hbad
    · have h12 : i₁ = i₂ := by simpa using hs2
      exact ⟨m, seq, pars, 0, b, hm1, hmw, hs0, hsm, hp0, hpm, by omega, hbm,
        hs0.trans h12, hsb, hsteps⟩
    · exact ⟨m, seq, pars, a, b, hm1, hmw, hs0, hsm, hp0, hpm, hab, hbm, hsa, hsb, hsteps⟩

/-- Soundness of `acceptsPid`: any realized profile accepted at the root yields a genuine `3-DPTP`
solution in `digraphOfBits n adj`. -/
theorem hasThreeDPTP_of_acceptsPid {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code pid : ℕ}
    {p : Bool} (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    {C : Finset (Fin n)} (hdisjS : Disjoint C (sepFinset w n v₁ v₂ v₃ v₄ code))
    (hreal : RealizesPid w n adj v₁ v₂ v₃ v₄ code C pid)
    (hacc : acceptsPid w n v₁ v₂ v₃ v₄ p code pid = true) :
    HasThreeDPTP (digraphOfBits n adj) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ ⟨v₄, hv₄⟩
      (if p then 1 else 0) := by
  obtain ⟨hval, Q, hQ, hdisjQ⟩ := hreal
  obtain ⟨_, hv⟩ := isValidPid_elim hval
  rw [acceptsPid_eq_true_iff] at hacc
  set i₁ := canonSlot w n v₁ v₂ v₃ v₄ code v₁
  set i₂ := canonSlot w n v₁ v₂ v₃ v₄ code v₂
  set i₃ := canonSlot w n v₁ v₂ v₃ v₄ code v₃
  set i₄ := canonSlot w n v₁ v₂ v₃ v₄ code v₄
  have hacc' :
      let init := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
      let res := (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5] init
      (res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)) = true := by
    obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  obtain ⟨m, seq, pars, a, b, hm1, _, hs0, hsm, hp0, hpm, hab, hbm, hsa, hsb, hsteps⟩ :=
    acceptStep_extract_walk hacc'
  have hin1 : inSep w n v₁ v₂ v₃ v₄ code v₁ = true := inSep_eq_true_iff.mpr ⟨0, by omega, rfl⟩
  have hin2 : inSep w n v₁ v₂ v₃ v₄ code v₂ = true := inSep_eq_true_iff.mpr ⟨1, by omega, rfl⟩
  have hin3 : inSep w n v₁ v₂ v₃ v₄ code v₃ = true := inSep_eq_true_iff.mpr ⟨2, by omega, rfl⟩
  have hin4 : inSep w n v₁ v₂ v₃ v₄ code v₄ = true := inSep_eq_true_iff.mpr ⟨3, by omega, rfl⟩
  obtain ⟨hi1_lt, hi1_val, hi1_can⟩ := canonSlot_spec_of_inSep hin1
  obtain ⟨_, hi2_val, _⟩ := canonSlot_spec_of_inSep hin2
  obtain ⟨_, hi3_val, _⟩ := canonSlot_spec_of_inSep hin3
  obtain ⟨_, hi4_val, _⟩ := canonSlot_spec_of_inSep hin4
  have hseq_lt_can : ∀ t ≤ m, seq t < w + 5 ∧ isCanonSlot n v₁ v₂ v₃ v₄ code (seq t) = true := by
    intro t ht
    induction t with
    | zero => rw [hs0]; exact ⟨hi1_lt, hi1_can⟩
    | succ t iht =>
      obtain ⟨hlt, _⟩ := iht (by omega)
      have hst := hsteps t (by omega)
      obtain ⟨_, hjlt, hcanJ, _, _⟩ := hv (seq t) hlt hst.1
      rw [hst.2.1]; exact ⟨hjlt, hcanJ⟩
  have hseq_inj : ∀ r s, r ≤ m → s ≤ m → seq r = seq s → r = s := by
    have hwf : ∀ k r s, r + s = k → r ≤ m → s ≤ m → seq r = seq s → r = s := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro r s hrs hr hs heq
        rcases r with _ | r
        · rcases s with _ | s
          · rfl
          · exact absurd (heq.symm.trans hs0) (hsteps s (by omega)).2.2.2
        · rcases s with _ | s
          · exact absurd (heq.trans hs0) (hsteps r (by omega)).2.2.2
          · have hrst := hsteps r (by omega)
            have hsst := hsteps s (by omega)
            have hinj := (hv (seq r) (hseq_lt_can r (by omega)).1 hrst.1).2.2.2.2
            have hpeq : seq r = seq s :=
              (hinj (seq s) (hseq_lt_can s (by omega)).1 hsst.1
                (hsst.2.1.symm.trans (heq.symm.trans hrst.2.1))).symm
            exact congrArg Nat.succ (ihk (r + s) (by omega) r s rfl (by omega) (by omega) hpeq)
    exact fun r s ↦ hwf (r + s) r s rfl
  -- Build the concatenated simple dipath `P : v₁ → v₄` visiting every `slot (seq t)` in order!
  have hn : 0 < n := by omega
  let sv : ℕ → Fin n := fun t ↦ ⟨slotVal n v₁ v₂ v₃ v₄ code (seq t), slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩
  have hbuild' : ∀ k ≤ m,
      ∃ P : List (Fin n),
        (digraphOfBits n adj).IsDipath (sv 0) (sv k) P ∧
        pathParity P = (if pars k then 1 else 0) ∧
        (∀ x ∈ P, (∃ t ≤ k, x = sv t) ∨
          (x ∈ C ∧ ∃ t < k, ∃ hlt : seq t < w + 5, x ∈ Q ⟨seq t, hlt⟩)) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ ≤ k →
          ∃ pre mid suf : List (Fin n), P = pre ++ sv t₁ :: mid ++ sv t₂ :: suf) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[sv 0], isDipath_singleton _ _, by simp [pathParity_eq_length, hp0],
        fun x hx ↦ Or.inl ⟨0, le_rfl, by simpa using hx⟩, fun _ _ h1 h2 ↦ by omega⟩
    | succ k ihk =>
      intro hk
      obtain ⟨P₁, hP₁, hpar1, hmem1, hord1⟩ := ihk (by omega)
      have hst := hsteps k (by omega)
      have hklt : seq k < w + 5 := (hseq_lt_can k (by omega)).1
      obtain ⟨hlt1, hlt2, hQseg, hQpar, hQint⟩ := hQ ⟨seq k, hklt⟩ hst.1
      have hQseg' : (digraphOfBits n adj).IsDipath (sv k) (sv (k + 1)) (Q ⟨seq k, hklt⟩) := by
        convert hQseg using 1; exact Fin.ext (by simp [sv, hst.2.1])
      have hmemS : ∀ t ≤ m, sv t ∈ sepFinset w n v₁ v₂ v₃ v₄ code := fun t ht ↦ by
        simp only [mem_sepFinset_iff, inSep_eq_true_iff]
        exact ⟨seq t, (hseq_lt_can t ht).1, rfl⟩
      have hdisj_seg : ∀ x, x ∈ P₁ → x ∈ Q ⟨seq k, hklt⟩ → x = sv k := by
        intro x hx1 hx2
        by_contra hxne
        by_cases hxend : x = sv (k + 1)
        · subst hxend
          rcases hmem1 (sv (k + 1)) hx1 with ⟨t, htk, hteq⟩ | ⟨hxC, _⟩
          · have hEq := slotVal_inj_of_isCanon (hseq_lt_can (k + 1) hk).2
              (hseq_lt_can t (by omega)).2 (congrArg Fin.val hteq)
            have := hseq_inj (k + 1) t hk (by omega) hEq; omega
          · exact Finset.disjoint_left.mp hdisjS hxC (hmemS (k + 1) hk)
        · have hxC : x ∈ C := hQint x hx2
            (fun h ↦ hxne (Fin.ext (congrArg Fin.val h)))
            (fun h ↦ hxend (Fin.ext (by simpa [sv, hst.2.1] using congrArg Fin.val h)))
          rcases hmem1 x hx1 with ⟨t, htk, rfl⟩ | ⟨_, t, htk, htlt, hxQt⟩
          · exact Finset.disjoint_left.mp hdisjS hxC (hmemS t (by omega))
          · have hne_idx : (⟨seq t, htlt⟩ : Fin (w + 5)) ≠ ⟨seq k, hklt⟩ := fun heq ↦ by
              have := hseq_inj t k (by omega) (by omega) (congrArg Fin.val heq); omega
            exact hdisjQ _ _ hne_idx (hsteps t (by omega)).1 hst.1 x hxC hxQt hx2
      obtain ⟨hcat, hcat_par⟩ := isDipath_append_of_inter_eq hP₁ hQseg' hdisj_seg
      refine ⟨P₁ ++ (Q ⟨seq k, hklt⟩).tail, hcat, ?_, ?_, ?_⟩
      · rw [hcat_par, hpar1, hQpar, hst.2.2.1]
        cases pars k <;> cases decide ((pSlotVal w pid (seq k) - 1) % 2 = 1) <;> decide
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases hmem1 x hx1 with ⟨t, htk, rfl⟩ | ⟨hxC, t, htk, htlt, hxQt⟩
          · exact Or.inl ⟨t, Nat.le_succ_of_le htk, rfl⟩
          · exact Or.inr ⟨hxC, t, Nat.lt_succ_of_lt htk, htlt, hxQt⟩
        · have hx2' := List.mem_of_mem_tail hx2
          by_cases hx_k : x = sv k
          · exact Or.inl ⟨k, Nat.le_succ k, hx_k⟩
          · by_cases hx_k1 : x = sv (k + 1)
            · exact Or.inl ⟨k + 1, le_rfl, hx_k1⟩
            · have hxC : x ∈ C := hQint x hx2'
                (fun h ↦ hx_k (Fin.ext (congrArg Fin.val h)))
                (fun h ↦ hx_k1 (Fin.ext (by simpa [sv, hst.2.1] using congrArg Fin.val h)))
              exact Or.inr ⟨hxC, k, Nat.lt_succ_self k, hklt, hx2'⟩
      · intro t₁ t₂ ht12 ht2
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le ht2) with hlt2' | rfl
        · -- `t₂ ≤ k`
          obtain ⟨pre, mid, suf, hP₁_eq⟩ := hord1 t₁ t₂ ht12 (by omega)
          refine ⟨pre, mid, suf ++ (Q ⟨seq k, hklt⟩).tail, ?_⟩
          rw [hP₁_eq]; simp [List.append_assoc]
        · -- `t₂ = k + 1`
          have ht1_mem : sv t₁ ∈ P₁ := by
            rcases Nat.eq_or_lt_of_le (show t₁ ≤ k by omega) with rfl | hlt1k
            · exact isDipath_end_mem hP₁
            · obtain ⟨pre, mid, suf, hP₁_eq⟩ := hord1 t₁ k hlt1k le_rfl
              rw [hP₁_eq]; simp
          obtain ⟨pre, suf1, hP₁_eq⟩ := List.append_of_mem ht1_mem
          have hQne : Q ⟨seq k, hklt⟩ ≠ [] := isDipath_ne_nil hQseg'
          rcases hQc : Q ⟨seq k, hklt⟩ with _ | ⟨q0, qs⟩
          · exact absurd hQc hQne
          have hq0 : q0 = sv k := Option.some.inj (by simpa [hQc] using hQseg'.2.1)
          have hqs_ne : qs ≠ [] := by
            intro h; subst h
            have hl := hQseg'.2.2.1; rw [hQc] at hl
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            have hEq := slotVal_inj_of_isCanon (hseq_lt_can k (by omega)).2
              (hseq_lt_can (k + 1) hk).2 (congrArg Fin.val (hq0.symm.trans hl))
            have := hseq_inj k (k + 1) (by omega) hk hEq; omega
          have hqs_last : qs.getLast hqs_ne = sv (k + 1) := by
            have : qs.getLast? = some (sv (k + 1)) := by
              cases qs with
              | nil => exact absurd rfl hqs_ne
              | cons _ _ => simpa [hQc] using hQseg'.2.2.1
            rw [List.getLast?_eq_some_getLast hqs_ne] at this
            exact Option.some.inj this
          have hqs_eq : qs = qs.dropLast ++ [sv (k + 1)] := by
            conv_lhs => rw [← List.dropLast_append_getLast hqs_ne, hqs_last]
          refine ⟨pre, suf1 ++ qs.dropLast, [], ?_⟩
          rw [hP₁_eq, List.tail_cons, hqs_eq]
          simp [List.append_assoc]
  obtain ⟨P, hP, hPpar, _, hPord⟩ := hbuild' m le_rfl
  obtain ⟨pre, mid, suf, hPeq⟩ := hPord a b hab hbm
  have hsv0 : sv 0 = ⟨v₁, hv₁⟩ := Fin.ext (by simp only [sv, hs0]; exact hi1_val)
  have hsva : sv a = ⟨v₂, hv₂⟩ := Fin.ext (by simp only [sv, hsa]; exact hi2_val)
  have hsvb : sv b = ⟨v₃, hv₃⟩ := Fin.ext (by simp only [sv, hsb]; exact hi3_val)
  have hsvm : sv m = ⟨v₄, hv₄⟩ := Fin.ext (by simp only [sv, hsm]; exact hi4_val)
  rw [hasThreeDPTP_iff_ordered_dipath]
  exact ⟨P, pre, mid, suf, hsv0 ▸ hsvm ▸ hP, by rw [hPpar, hpm], hsva ▸ hsvb ▸ hPeq⟩

/-- **Unconditional soundness of `decideThreeDPTP`**: on ANY digraph (regardless of treewidth),
if `decideThreeDPTP` returns `true`, then `HasThreeDPTP` holds. -/
theorem decideThreeDPTP_sound {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ} {p : Bool}
    (hdec : decideThreeDPTP w n adj v₁ v₂ v₃ v₄ p = true) :
    ∃ (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n),
      HasThreeDPTP (digraphOfBits n adj) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ ⟨v₄, hv₄⟩
        (if p then 1 else 0) := by
  rw [decideThreeDPTP_eq_true_iff_exists] at hdec
  obtain ⟨hv₁, hv₂, hv₃, hv₄, _, code, hcode, pid, hpid, hrm, hacc⟩ := hdec
  have hsound := tableSound_finalTable (w := w) (adj := adj) hv₁ hv₂ hv₃ hv₄
  have hreal := realizesPid_of_rootMask hv₁ hv₂ hv₃ hv₄ hsound hcode pid hpid hrm
  exact ⟨hv₁, hv₂, hv₃, hv₄,
    hasThreeDPTP_of_acceptsPid hv₁ hv₂ hv₃ hv₄ Finset.sdiff_disjoint hreal hacc⟩

end SeparatorProfileSound

end Papers.arxiv_2407_00237

