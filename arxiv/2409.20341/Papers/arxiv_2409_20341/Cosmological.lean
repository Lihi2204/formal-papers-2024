module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.CosmoCert12
public import Papers.arxiv_2409_20341.CosmoCert3
public import Papers.arxiv_2409_20341.CosmoCert4
public import Papers.arxiv_2409_20341.CosmoCert5
public import Papers.arxiv_2409_20341.CosmoCert6
public import Papers.arxiv_2409_20341.CosmoCert7
public import Papers.arxiv_2409_20341.CosmoCert8
public import Papers.arxiv_2409_20341.CosmoCert9
public import Papers.arxiv_2409_20341.D9Collapse

/-!
# Conway's Cosmological Theorem (Theorem 5 & Equation (2))

Chains the 9 kernel-verified cosmological step certificates `D_0 → D_1 → ... → D_9` with the
acyclic `D_9` exhaustion and 15-step decay into Conway's 94-element periodic table `E` to establish:

## Main definitions

- `dayNAtomicFactors`: the set `E_n = L_out(AtomicF ∘ Audio^n ∘ Src)` of all atomic factors of
  words in `L_out(Audio^n)` (Section 3.3, `main.tex:734`).

## Main results

- `dayNAtomicFactors_eq_periodicElements`: `E_n = E` for every `n ≥ 24`.
- `atomicFactor_audio_25_equiv_24`: Equation (2) (`main.tex:755`),
  `AtomicF ∘ Audio^25 ∘ Src ≡ AtomicF ∘ Audio^24 ∘ Src`.
- `cosmological_theorem`: Theorem 5 (`thm:cosmological`, `main.tex:730–732`) — for every word
  `x ∈ W_day-one` over `A = {1, 2, 3, d}` and every `n ≥ 24`, the `n`-th audioactive derivation
  of `x` splits into atoms belonging to `E`.
- `cosmological_theorem_pnat`: the `ℕ+^*` version (Introduction, `main.tex:166–167`) — for every
  word `w : List ℕ+` and every `n ≥ 26`, `(audioactivePNat^[n] w).map projSym` splits into atoms
  belonging to `E`.
-/

namespace Papers.arxiv_2409_20341

public section

/-- The set `E_n = L_out(AtomicF ∘ Audio^n ∘ Src)` of all atomic factors of all words in
`L_out(Audio^n)` (Section 3.3, `main.tex:734`). -/
def dayNAtomicFactors (n : ℕ) : Set (List Sym) :=
  ((atomicFactorTransducer.comp (audioTransducer.pow n)).comp
    (FST.srcTransducer.{0, 0, 0} Sym)).outputLang

theorem mem_dayNAtomicFactors_iff (n : ℕ) (v : List Sym) :
    v ∈ dayNAtomicFactors n ↔
      v ∈ ((atomicFactorTransducer.comp (audioTransducer.pow n)).comp
        (FST.srcTransducer.{0, 0, 0} Sym)).outputLang := Iff.rfl

theorem mem_dayNAtomicFactors_succ_iff (n : ℕ) (v : List Sym) :
    v ∈ dayNAtomicFactors (n + 1) ↔
      ∃ u ∈ dayNAtomicFactors n, u ∈ DayOne ∧ IsAtomicFactor v (audioactive u) :=
  mem_outputLang_atomicFactor_pow_succ_iff n v

private theorem dayNAtomicFactors_zero_subset {v : List Sym} (hv : v ∈ dayNAtomicFactors 0) :
    atomCompactDFA.acceptsNat (v.map fun a ↦ a.toFin.val) = true := by
  rw [mem_dayNAtomicFactors_iff, FST.outputLang_comp_src, FST.mem_outputLang_iff] at hv
  obtain ⟨x, hx⟩ := hv
  rw [FST.translates_comp_iff] at hx
  obtain ⟨y, hy_pow, hy_af⟩ := hx
  obtain ⟨hy_day, hv_atf⟩ := (translates_atomicFactor_iff y v).mp hy_af
  obtain ⟨hsf, hv_at⟩ := isAtomicFactor_iff.mp hv_atf
  obtain ⟨p, s, hpvs⟩ := isSplittingFactor_iff.mp hsf
  have hy_eq : y = p ++ v ++ s := by
    simpa [List.append_assoc] using (splitsInto_iff.mp hpvs).1
  have hv_day : v ∈ DayOne := by
    rw [mem_dayOne_iff] at hy_day ⊢
    intro a hq
    exact hy_day a (hq.trans ⟨p, s, hy_eq.symm⟩)
  exact (atomCompactDFA_acceptsNat_iff v).mpr ⟨hv_day, hv_at⟩

private theorem dayNAtomicFactors_nine_subset {v : List Sym} (hv : v ∈ dayNAtomicFactors 9) :
    cosmoDFA_9.acceptsNat (v.map fun a ↦ a.toFin.val) = true := by
  obtain ⟨u₈, h₈, hd₈, hf₉⟩ := (mem_dayNAtomicFactors_succ_iff 8 v).mp hv
  obtain ⟨u₇, h₇, hd₇, hf₈⟩ := (mem_dayNAtomicFactors_succ_iff 7 u₈).mp h₈
  obtain ⟨u₆, h₆, hd₆, hf₇⟩ := (mem_dayNAtomicFactors_succ_iff 6 u₇).mp h₇
  obtain ⟨u₅, h₅, hd₅, hf₆⟩ := (mem_dayNAtomicFactors_succ_iff 5 u₆).mp h₆
  obtain ⟨u₄, h₄, hd₄, hf₅⟩ := (mem_dayNAtomicFactors_succ_iff 4 u₅).mp h₅
  obtain ⟨u₃, h₃, hd₃, hf₄⟩ := (mem_dayNAtomicFactors_succ_iff 3 u₄).mp h₄
  obtain ⟨u₂, h₂, hd₂, hf₃⟩ := (mem_dayNAtomicFactors_succ_iff 2 u₃).mp h₃
  obtain ⟨u₁, h₁, hd₁, hf₂⟩ := (mem_dayNAtomicFactors_succ_iff 1 u₂).mp h₂
  obtain ⟨u₀, h₀, hd₀, hf₁⟩ := (mem_dayNAtomicFactors_succ_iff 0 u₁).mp h₁
  have ha₀ := dayNAtomicFactors_zero_subset h₀
  have ha₁ := cosmoStep_1_sound u₀ u₁ ha₀ hd₀ hf₁
  have ha₂ := cosmoStep_2_sound u₁ u₂ ha₁ hd₁ hf₂
  have ha₃ := cosmoStep_3_sound u₂ u₃ ha₂ hd₂ hf₃
  have ha₄ := cosmoStep_4_sound u₃ u₄ ha₃ hd₃ hf₄
  have ha₅ := cosmoStep_5_sound u₄ u₅ ha₄ hd₄ hf₅
  have ha₆ := cosmoStep_6_sound u₅ u₆ ha₅ hd₅ hf₆
  have ha₇ := cosmoStep_7_sound u₆ u₇ ha₆ hd₆ hf₇
  have ha₈ := cosmoStep_8_sound u₇ u₈ ha₇ hd₇ hf₈
  exact cosmoStep_9_sound u₈ v ha₈ hd₈ hf₉

private theorem atomicStepPow_append_one {k : ℕ} {u w v : List Sym}
    (h1 : AtomicStepPow k u w) (h2 : IsAtomicFactor v (audioactive w)) :
    AtomicStepPow (k + 1) u v := by
  induction k generalizing u with
  | zero =>
    rw [atomicStepPow_zero_iff] at h1
    subst h1
    exact (atomicStepPow_succ_iff 0 u v).mpr ⟨v, h2, (atomicStepPow_zero_iff v v).mpr rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, hrest⟩ := (atomicStepPow_succ_iff k u w).mp h1
    exact (atomicStepPow_succ_iff (k + 1) u v).mpr ⟨t, ht, ih hrest⟩

private theorem exists_atomicStepPow_of_mem_dayNAtomicFactors (m k : ℕ) {v : List Sym}
    (hv : v ∈ dayNAtomicFactors (m + k)) :
    ∃ u ∈ dayNAtomicFactors m, AtomicStepPow k u v := by
  induction k generalizing v with
  | zero => exact ⟨v, hv, (atomicStepPow_zero_iff v v).mpr rfl⟩
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega] at hv
    obtain ⟨w, hw_mem, _, hv_w⟩ := (mem_dayNAtomicFactors_succ_iff (m + k) v).mp hv
    obtain ⟨u, hu_mem, hstep⟩ := ih hw_mem
    exact ⟨u, hu_mem, atomicStepPow_append_one hstep hv_w⟩

/-- Exact characterization of `E_n` for all `n ≥ 24`: `E_n = E`, Conway's 94-element periodic
table (Section 3.3, `main.tex:757–763`). -/
theorem dayNAtomicFactors_eq_periodicElements (n : ℕ) (hn : 24 ≤ n) :
    dayNAtomicFactors n = (periodicElements : Set (List Sym)) := by
  ext v
  simp only [Finset.mem_coe]
  constructor
  · intro hv
    obtain ⟨k, rfl⟩ : ∃ k, n = 24 + k := ⟨n - 24, by omega⟩
    obtain ⟨w, hw24, hk⟩ := exists_atomicStepPow_of_mem_dayNAtomicFactors 24 k hv
    obtain ⟨u, hu9, h15⟩ := exists_atomicStepPow_of_mem_dayNAtomicFactors 9 15 hw24
    have hw_mem : w ∈ periodicElements :=
      d9_decays_to_periodicElements (dayNAtomicFactors_nine_subset hu9) h15
    exact periodicElements_closed_atomicStepPow k hw_mem hk
  · intro hv
    exact periodicElements_subset_outputLang n hv

/-- Equation (2) of `arXiv:2409.20341` (`main.tex:755`):
`AtomicF ∘ Audio^25 ∘ Src ≡ AtomicF ∘ Audio^24 ∘ Src`. -/
theorem atomicFactor_audio_25_equiv_24 :
    ((atomicFactorTransducer.comp (audioTransducer.pow 25)).comp
      (FST.srcTransducer.{0, 0, 0} Sym)).Equiv
    ((atomicFactorTransducer.comp (audioTransducer.pow 24)).comp
      (FST.srcTransducer.{0, 0, 0} Sym)) := by
  rw [FST.equiv_iff]
  intro u v
  have hu : u = [] := FST.list_pempty_eq_nil u
  subst hu
  have hmem : ∀ m,
      (((atomicFactorTransducer.comp (audioTransducer.pow m)).comp
          (FST.srcTransducer.{0, 0, 0} Sym)).Translates [] v) ↔ v ∈ dayNAtomicFactors m := by
    intro m
    rw [mem_dayNAtomicFactors_iff, FST.mem_outputLang_iff]
    constructor
    · intro h; exact ⟨[], h⟩
    · rintro ⟨w, hw⟩; rwa [FST.list_pempty_eq_nil w] at hw
  rw [hmem 25, hmem 24, dayNAtomicFactors_eq_periodicElements 25 (by omega),
    dayNAtomicFactors_eq_periodicElements 24 (by omega)]

/-- General stabilization for all `n ≥ 24`:
`AtomicF ∘ Audio^n ∘ Src ≡ AtomicF ∘ Audio^24 ∘ Src`. -/
theorem atomicFactor_audio_ge_24_equiv (n : ℕ) (hn : 24 ≤ n) :
    ((atomicFactorTransducer.comp (audioTransducer.pow n)).comp
      (FST.srcTransducer.{0, 0, 0} Sym)).Equiv
    ((atomicFactorTransducer.comp (audioTransducer.pow 24)).comp
      (FST.srcTransducer.{0, 0, 0} Sym)) := by
  rw [FST.equiv_iff]
  intro u v
  have hu : u = [] := FST.list_pempty_eq_nil u
  subst hu
  have hmem : ∀ m,
      (((atomicFactorTransducer.comp (audioTransducer.pow m)).comp
          (FST.srcTransducer.{0, 0, 0} Sym)).Translates [] v) ↔ v ∈ dayNAtomicFactors m := by
    intro m
    rw [mem_dayNAtomicFactors_iff, FST.mem_outputLang_iff]
    constructor
    · intro h; exact ⟨[], h⟩
    · rintro ⟨w, hw⟩; rwa [FST.list_pempty_eq_nil w] at hw
  rw [hmem n, hmem 24, dayNAtomicFactors_eq_periodicElements n hn,
    dayNAtomicFactors_eq_periodicElements 24 (by omega)]

/-- **Theorem 5 (Cosmological Theorem)** (`thm:cosmological`, `main.tex:730–732`):
For every word `x` over `A = {1, 2, 3, d}` without `aaaa` subwords (`x ∈ DayOne`), and every
`n ≥ 24`, the `n`-th audioactive derivation `audioactive^[n] x` splits into atoms belonging to
Conway's 94-element periodic table `E = periodicElements`. -/
theorem cosmological_theorem (x : List Sym) (hx : x ∈ DayOne) (n : ℕ) (hn : 24 ≤ n) :
    ∃ us : List (List Sym),
      SplitsInto (audioactive^[n] x) us ∧ ∀ u ∈ us, IsAtom u ∧ u ∈ periodicElements := by
  by_cases hnil : audioactive^[n] x = []
  · refine ⟨[], ?_, fun _ hu ↦ by cases hu⟩
    rw [hnil]
    exact splitsInto_iff.mpr ⟨rfl, fun k ↦ by simpa using audioactive_iterate_nil k⟩
  · obtain ⟨us, hus_sp, hus_at⟩ := exists_atomic_splitting (audioactive^[n] x) hnil
    refine ⟨us, hus_sp, fun u hu ↦ ⟨hus_at u hu, ?_⟩⟩
    have hu_sf : IsSplittingFactor u (audioactive^[n] x) :=
      splitsInto_mem_isSplittingFactor hus_sp hu
    have hu_atf : IsAtomicFactor u (audioactive^[n] x) :=
      isAtomicFactor_iff.mpr ⟨hu_sf, hus_at u hu⟩
    have hxn_day : audioactive^[n] x ∈ DayOne := audioactive_iterate_mem_dayOne x n (by omega)
    have hu_mem : u ∈ dayNAtomicFactors n := by
      rw [mem_dayNAtomicFactors_iff, FST.outputLang_comp_src, FST.mem_outputLang_iff]
      refine ⟨x, ?_⟩
      rw [FST.translates_comp_iff]
      exact ⟨audioactive^[n] x,
        (translates_audio_pow_iff n x (audioactive^[n] x)).mpr ⟨Or.inr hx, rfl⟩,
        (translates_atomicFactor_iff _ u).mpr ⟨hxn_day, hu_atf⟩⟩
    have heq := dayNAtomicFactors_eq_periodicElements n hn
    rw [heq] at hu_mem
    exact Finset.mem_coe.mp hu_mem

private theorem projSym_val_of_ne_d {k : ℕ+} {a : Sym} (h : projSym k = a) (hne : a ≠ .d) :
    k.val = a.toFin.val + 1 := by
  have hk := k.pos
  by_cases h4 : 4 ≤ k.val
  · exact absurd (h.symm.trans (projSym_eq_d_of_ge h4)) hne
  · have : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases this with h1 | h2 | h3
    · rw [projSym_eq_one_of_val h1] at h; subst h; rw [Sym.toFin_val_one, h1]
    · rw [projSym_eq_two_of_val h2] at h; subst h; rw [Sym.toFin_val_two, h2]
    · rw [projSym_eq_three_of_val h3] at h; subst h; rw [Sym.toFin_val_three, h3]

/-- Day-2 projection lemma: for any word `w : List ℕ+`, the projection of its second audioactive
derivation onto `A = {1, 2, 3, d}` lies in `W_day-one` (contains no `aaaa` subword). -/
theorem dayTwo_map_projSym_mem_dayOne (w : List ℕ+) :
    (audioactivePNat^[2] w).map projSym ∈ DayOne := by
  rw [mem_dayOne_iff]
  intro a ⟨l, r, hlr⟩
  set y := audioactivePNat^[2] w
  have hlen : y.length = l.length + 4 + r.length := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at this
    omega
  have hy_get : ∀ i (hi : i < 4), projSym (y[l.length + i]'(by omega)) = a := by
    intro i hi
    have h1 := congrArg (fun xs : List Sym ↦ xs[l.length + i]?) hlr
    have h2 : (y.map projSym)[l.length + i]? = some (projSym (y[l.length + i]'(by omega))) := by
      simp [List.getElem?_map, List.getElem?_eq_getElem (by omega : l.length + i < y.length)]
    have h3 : (l ++ [a, a, a, a] ++ r)[l.length + i]? = some a := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp; omega)]
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi' with rfl | rfl | rfl | rfl <;> rfl
    rw [h2, h3] at h1
    exact (Option.some.inj h1).symm
  cases a with
  | d =>
    have hp0 : 4 ≤ (y[l.length]'(by omega)).val := by
      have h0 := hy_get 0 (by omega)
      simp only [Nat.add_zero] at h0
      by_contra hlt
      have hv := (y[l.length]'(by omega)).pos
      have : (y[l.length]'(by omega)).val = 1 ∨ (y[l.length]'(by omega)).val = 2 ∨
          (y[l.length]'(by omega)).val = 3 := by omega
      rcases this with h | h | h
      · rw [projSym_eq_one_of_val h] at h0; cases h0
      · rw [projSym_eq_two_of_val h] at h0; cases h0
      · rw [projSym_eq_three_of_val h] at h0; cases h0
    have hp1 : 4 ≤ (y[l.length + 1]'(by omega)).val := by
      have h1 := hy_get 1 (by omega)
      by_contra hlt
      have hv := (y[l.length + 1]'(by omega)).pos
      have : (y[l.length + 1]'(by omega)).val = 1 ∨ (y[l.length + 1]'(by omega)).val = 2 ∨
          (y[l.length + 1]'(by omega)).val = 3 := by omega
      rcases this with h | h | h
      · rw [projSym_eq_one_of_val h] at h1; cases h1
      · rw [projSym_eq_two_of_val h] at h1; cases h1
      · rw [projSym_eq_three_of_val h] at h1; cases h1
    have hinf : [y[l.length]'(by omega), y[l.length + 1]'(by omega)] <:+: y := by
      refine ⟨y.take l.length, y.drop (l.length + 2), ?_⟩
      have hsplit : y = y.take l.length ++ (y.drop l.length).take 2 ++ y.drop (l.length + 2) := by
        rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have ht2 : (y.drop l.length).take 2 =
          [y[l.length]'(by omega), y[l.length + 1]'(by omega)] := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
          have hj' : j = 0 ∨ j = 1 := by simp at hj2; omega
          rcases hj' with rfl | rfl <;> simp
      rw [← ht2]
      exact hsplit.symm
    exact dayTwo_no_adj_ge_four w _ _ hp0 hp1 hinf
  | one | two | three =>
    set a₀ := y[l.length]'(by omega)
    have h4 : [a₀, a₀, a₀, a₀] <:+: y := by
      refine ⟨y.take l.length, y.drop (l.length + 4), ?_⟩
      have hsplit : y = y.take l.length ++ (y.drop l.length).take 4 ++ y.drop (l.length + 4) := by
        rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have ht4 : (y.drop l.length).take 4 = [a₀, a₀, a₀, a₀] := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
          have hj4 : j < 4 := by simp at hj2; omega
          have hjeq : y[l.length + j]'(by omega) = a₀ := by
            apply PNat.eq
            have h1 := projSym_val_of_ne_d (hy_get j hj4) (by decide)
            have h0 := projSym_val_of_ne_d (by simpa using hy_get 0 (by omega)) (by decide)
            exact h1.trans h0.symm
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj' with rfl | rfl | rfl | rfl <;> simpa using hjeq
      rw [← ht4]
      exact hsplit.symm
    exact one_day_theorem (audioactivePNat w) a₀ h4

/-- **Cosmological Theorem over `ℕ+^*`** (Introduction, `main.tex:166–167`):
For every finite sequence `w : List ℕ+` of positive integers and every `n ≥ 26`, the projection
of its `n`-th audioactive derivation onto `A = {1, 2, 3, d}` splits into atoms belonging to
Conway's 94-element periodic table `E`. -/
theorem cosmological_theorem_pnat (w : List ℕ+) (n : ℕ) (hn : 26 ≤ n) :
    ∃ us : List (List Sym),
      SplitsInto ((audioactivePNat^[n] w).map projSym) us ∧
        ∀ u ∈ us, IsAtom u ∧ u ∈ periodicElements := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [audioactivePNat_iterate_projSym_comm w m]
  exact cosmological_theorem ((audioactivePNat^[2] w).map projSym)
    (dayTwo_map_projSym_mem_dayOne w) m (by omega)

/-! ### Concrete ground witnesses and Introduction examples -/

/-- Introduction example (`main.tex:158`): `55555 → 55 → 25 → 1215 → 11121115 → 31123115`. -/
theorem intro_example_55555 :
    let w₀ : List ℕ+ := [5, 5, 5, 5, 5]
    audioactivePNat w₀ = [5, 5] ∧
    audioactivePNat^[2] w₀ = [2, 5] ∧
    audioactivePNat^[3] w₀ = [1, 2, 1, 5] ∧
    audioactivePNat^[4] w₀ = [1, 1, 1, 2, 1, 1, 1, 5] ∧
    audioactivePNat^[5] w₀ = [3, 1, 1, 2, 3, 1, 1, 5] := by
  decide

/-- Hydrogen (`22`) is a fixed point of `audioactive` and a common element in `E`. -/
theorem hydrogen_fixed_point :
    audioactive [.two, .two] = [.two, .two] ∧ [.two, .two] ∈ periodicElements ∧
      Element.H.isCommon = true :=
  ⟨rfl, mem_periodicElements_iff.mpr ⟨.H, rfl⟩, rfl⟩

/-- Non-vacuity witness for `cosmological_theorem`: the seed `3` (`Element.U`, in `DayOne`) splits
at `n = 24` into atoms in `periodicElements`. -/
theorem cosmological_theorem_witness_three :
    [.three] ∈ DayOne ∧
    ∃ us : List (List Sym),
      SplitsInto (audioactive^[24] [.three]) us ∧ ∀ u ∈ us, IsAtom u ∧ u ∈ periodicElements := by
  have hday : [.three] ∈ DayOne := (element_word_isAtom .U).1
  exact ⟨hday, cosmological_theorem [.three] hday 24 (by omega)⟩

end

end Papers.arxiv_2409_20341
