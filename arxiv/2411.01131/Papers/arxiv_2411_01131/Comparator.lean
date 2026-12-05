module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.ElementaryGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quantum Comparator Circuit (Appendix E)

Explicit elementary-gate implementation of the classical-threshold quantum comparator `U_c^K`
(`main.tex:676-693`, Figs. 6–7):

- `andOrToffoli`: exact `8` single-qubit, `6` CNOT realization of both AND and OR Toffoli gates.
- `compLadderClean`, `comparatorCircuit`: `n`-qubit comparator `|k⟩|c⟩ ↦ |k⟩|c ⊕ [k ≥ K]⟩`
  using `≤ 16n + 34` single-qubit gates, `≤ 12n - 4` CNOTs, and `n - 1` strict pure ancillas.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

/-! ### Appendix E: Quantum Comparator `U_c^K` (`main.tex:676-693`) -/

/-- Running suffix/prefix comparison bit `d_j = decide (K % 2^(j+1) ≤ bitsToNat x % 2^(j+1))`
for comparing an `n`-bit register `reg` against classical threshold `K`. -/
def compBit {N n : ℕ} (reg : Fin n ↪ Fin N) (K j : ℕ) (x : Fin N → Bool) : Bool :=
  decide ((K % 2 ^ (j + 1)) ≤
    (∑ i : Fin n, if i.1 ≤ j then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0))

private theorem compBit_zero {N n : ℕ} (hn : 0 < n) (reg : Fin n ↪ Fin N) (K : ℕ)
    (x : Fin N → Bool) :
    compBit reg K 0 x = if Nat.testBit K 0 then x (reg ⟨0, hn⟩) else true := by
  simp only [compBit, zero_add, pow_one]
  have hsum :
      (∑ i : Fin n, if i.1 ≤ 0 then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
        if x (reg ⟨0, hn⟩) then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi
      have hgt : ¬(i.1 ≤ 0) := fun hle ↦ hi (Fin.ext (Nat.eq_zero_of_le_zero hle))
      simp [hgt]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Nat.testBit_zero]
  cases h : x (reg ⟨0, hn⟩) <;>
    (by_cases hk : K % 2 = 1
     · simp [hk]
     · simp [hk]; omega)

private theorem testBit_eq_decide_div_mod (K m : ℕ) :
    Nat.testBit K m = decide ((K / 2 ^ m) % 2 = 1) := by
  induction m generalizing K with
  | zero => simp [Nat.testBit_zero]
  | succ m ih =>
    rw [Nat.testBit_succ, ih (K / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private theorem compBit_succ {N n : ℕ} {j : ℕ} (hj : j + 1 < n) (reg : Fin n ↪ Fin N) (K : ℕ)
    (x : Fin N → Bool) :
    compBit reg K (j + 1) x =
      if Nat.testBit K (j + 1) then x (reg ⟨j + 1, hj⟩) && compBit reg K j x
      else x (reg ⟨j + 1, hj⟩) || compBit reg K j x := by
  simp only [compBit]
  set S_j : ℕ := ∑ i : Fin n, if i.1 ≤ j then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0
  set S_succ : ℕ :=
    ∑ i : Fin n, if i.1 ≤ j + 1 then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0
  have hS_lt : S_j < 2 ^ (j + 1) := by
    have hle : S_j ≤ ∑ i ∈ Finset.range (j + 1), 2 ^ i := by
      have : S_j = ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j),
          (if x (reg i) then 2 ^ (i : ℕ) else 0) := by
        rw [Finset.sum_filter]
      rw [this]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j),
              (if x (reg i) then 2 ^ (i : ℕ) else 0)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j), 2 ^ (i : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ by
              split_ifs
              · exact le_rfl
              · exact Nat.zero_le _
        _ = ∑ r ∈ Finset.range (j + 1), 2 ^ r := by
            refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.1)
              (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
              (fun i₁ _ i₂ _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, rfl⟩)
              (fun _ _ ↦ rfl)
    have hgeom : (∑ r ∈ Finset.range (j + 1), 2 ^ r) + 1 = 2 ^ (j + 1) := by
      induction (j + 1) with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    linarith
  have hS_eq : S_succ = S_j + if x (reg ⟨j + 1, hj⟩) then 2 ^ (j + 1) else 0 := by
    have hsplit : ∀ i : Fin n,
        (if i.1 ≤ j + 1 then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
          (if i.1 ≤ j then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) +
          (if i = ⟨j + 1, hj⟩ then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) := by
      intro i
      by_cases h1 : i.1 ≤ j
      · have hne : i ≠ ⟨j + 1, hj⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, show i.1 ≤ j + 1 by omega, hne]
      · by_cases h2 : i = ⟨j + 1, hj⟩
        · subst h2; simp [h1]
        · have hgt : ¬(i.1 ≤ j + 1) := fun hle ↦ h2 (Fin.ext (show i.1 = j + 1 by omega))
          simp [h1, h2, hgt]
    simp only [S_succ, S_j, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hK_eq : K % 2 ^ (j + 2) =
      K % 2 ^ (j + 1) + if Nat.testBit K (j + 1) then 2 ^ (j + 1) else 0 := by
    have htb := testBit_eq_decide_div_mod K (j + 1)
    have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) * 2 := by rw [pow_succ]
    have hdiv1 := Nat.div_add_mod K (2 ^ (j + 1))
    have hdiv2 := Nat.div_add_mod (K / 2 ^ (j + 1)) 2
    have hmod_lt : K % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt K (by positivity)
    have hbit_lt : (K / 2 ^ (j + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hdecomp : K = 2 ^ (j + 2) * ((K / 2 ^ (j + 1)) / 2) +
        (K % 2 ^ (j + 1) + 2 ^ (j + 1) * ((K / 2 ^ (j + 1)) % 2)) := by
      rw [hpow]; nlinarith
    have hrem_lt : K % 2 ^ (j + 1) + 2 ^ (j + 1) * ((K / 2 ^ (j + 1)) % 2) < 2 ^ (j + 2) := by
      rw [hpow]; nlinarith
    have hmod : K % 2 ^ (j + 2) = K % 2 ^ (j + 1) + 2 ^ (j + 1) * ((K / 2 ^ (j + 1)) % 2) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hmod, htb]
    by_cases h1 : (K / 2 ^ (j + 1)) % 2 = 1
    · simp [h1]
    · have h0 : (K / 2 ^ (j + 1)) % 2 = 0 := by omega
      simp [h0]
  have hK_lt : K % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt K (by positivity)
  rw [hS_eq, hK_eq]
  cases hkj : Nat.testBit K (j + 1) <;> cases hxj : x (reg ⟨j + 1, hj⟩) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.false_or,
      Bool.true_or, add_zero]
  · exact decide_eq_true (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Generalized AND/OR gate (Fig. 7, `main.tex:691`): flips `t` by `(x c₀ && x c₁)` if `isAnd`,
or by `(x c₀ || x c₁)` if `¬isAnd`, in EXACTLY `8` single-qubit gates and `6` CNOTs! -/
noncomputable def andOrToffoli {N : ℕ} (isAnd : Bool) (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) : Circuit N :=
  if isAnd then genToffoliCircuit true true false c₀ c₁ t h01 h0t h1t
  else genToffoliCircuit false false true c₀ c₁ t h01 h0t h1t

theorem isOver_elementary_andOrToffoli {N : ℕ} (isAnd : Bool) (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    (andOrToffoli isAnd c₀ c₁ t h01 h0t h1t).IsOver elementaryGateSet := by
  cases isAnd <;> exact isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _

theorem oneQubitCount_andOrToffoli {N : ℕ} (isAnd : Bool) (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    oneQubitCount (andOrToffoli isAnd c₀ c₁ t h01 h0t h1t) = 8 := by
  cases isAnd <;> simp [andOrToffoli, oneQubitCount_genToffoliCircuit]

theorem cnotCount_andOrToffoli {N : ℕ} (isAnd : Bool) (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    cnotCount (andOrToffoli isAnd c₀ c₁ t h01 h0t h1t) = 6 := by
  cases isAnd <;> simp [andOrToffoli, cnotCount_genToffoliCircuit]

theorem eval_andOrToffoli_ket {N : ℕ} (isAnd : Bool) (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) (x : Fin N → Bool) :
    Circuit.eval (andOrToffoli isAnd c₀ c₁ t h01 h0t h1t) (ket x) =
      ket (Function.update x t
        (x t ^^ if isAnd then (x c₀ && x c₁) else (x c₀ || x c₁))) := by
  cases isAnd
  · unfold andOrToffoli
    rw [ite_eq_right Bool.false_ne_true, eval_genToffoliCircuit_ket]
    congr 1; funext j
    by_cases hj : j = t
    · subst hj; simp only [Function.update_self]
      cases x j <;> cases x c₀ <;> cases x c₁ <;> rfl
    · simp [Function.update_of_ne hj]
  · unfold andOrToffoli
    rw [ite_eq_left rfl, eval_genToffoliCircuit_ket]
    congr 1; funext j
    by_cases hj : j = t
    · subst hj; simp only [Function.update_self]
      cases x j <;> cases x c₀ <;> cases x c₁ <;> rfl
    · simp [Function.update_of_ne hj]

/-- Forward comparator ladder computing `compBit reg K 0 .. compBit reg K r` into clean ancillas
`ancs 0 .. ancs r` (`r + 1 < n`). Uses `r` AND/OR Toffolis + at most `1` 1q/CNOT gate. -/
noncomputable def compLadderClean {N n : ℕ} (reg : Fin n ↪ Fin N) (K : ℕ) :
    ∀ {r : ℕ}, r + 1 < n → (ancs : Fin (r + 1) ↪ Fin N) →
      (∀ i j, reg i ≠ ancs j) → Circuit N
  | 0, hr, ancs, hdisj =>
      if Nat.testBit K 0 then
        [placeCnot (reg ⟨0, by omega⟩) (ancs ⟨0, by omega⟩) (hdisj ⟨0, by omega⟩ ⟨0, by omega⟩)]
      else [placeOne Gate.not (ancs ⟨0, by omega⟩)]
  | r + 1, hr, ancs, hdisj =>
      let ancs' : Fin (r + 1) ↪ Fin N :=
        ⟨fun j ↦ ancs ⟨j.1, by omega⟩, fun i j h ↦ Fin.ext (by
          simpa using congrArg Fin.val (ancs.injective h))⟩
      compLadderClean reg K (by omega) ancs' (fun i j ↦ hdisj i ⟨j.1, by omega⟩) ++
        andOrToffoli (Nat.testBit K (r + 1))
          (reg ⟨r + 1, by omega⟩) (ancs ⟨r, by omega⟩) (ancs ⟨r + 1, by omega⟩)
          (hdisj ⟨r + 1, by omega⟩ ⟨r, by omega⟩)
          (hdisj ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩)
          (fun h ↦ by have := ancs.injective h; simp at this)

theorem isOver_elementary_compLadderClean {N n r : ℕ} (reg : Fin n ↪ Fin N) (K : ℕ)
    (hr : r + 1 < n) (ancs : Fin (r + 1) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    (compLadderClean reg K hr ancs hdisj).IsOver elementaryGateSet := by
  induction r with
  | zero =>
    unfold compLadderClean
    split_ifs <;> (intro g hg; simp only [List.mem_singleton] at hg; subst hg)
    · exact placeCnot_mem_elementary _ _ _
    · exact placeOne_mem_elementary _ _
  | succ r ih =>
    unfold compLadderClean
    exact isOver_append (ih (by omega) _ _) (isOver_elementary_andOrToffoli _ _ _ _ _ _ _)

theorem oneQubitCount_compLadderClean_le {N n r : ℕ} (reg : Fin n ↪ Fin N) (K : ℕ)
    (hr : r + 1 < n) (ancs : Fin (r + 1) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    oneQubitCount (compLadderClean reg K hr ancs hdisj) ≤ 8 * r + 1 := by
  induction r with
  | zero =>
    unfold compLadderClean
    split_ifs <;> simp
  | succ r ih =>
    unfold compLadderClean
    rw [oneQubitCount_append, oneQubitCount_andOrToffoli]
    have := ih (by omega) (⟨fun j ↦ ancs ⟨j.1, by omega⟩, fun i j h ↦ Fin.ext (by
      simpa using congrArg Fin.val (ancs.injective h))⟩) (fun i j ↦ hdisj i ⟨j.1, by omega⟩)
    omega

theorem cnotCount_compLadderClean_le {N n r : ℕ} (reg : Fin n ↪ Fin N) (K : ℕ)
    (hr : r + 1 < n) (ancs : Fin (r + 1) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    cnotCount (compLadderClean reg K hr ancs hdisj) ≤ 6 * r + 1 := by
  induction r with
  | zero =>
    unfold compLadderClean
    split_ifs <;> simp
  | succ r ih =>
    unfold compLadderClean
    rw [cnotCount_append, cnotCount_andOrToffoli]
    have := ih (by omega) (⟨fun j ↦ ancs ⟨j.1, by omega⟩, fun i j h ↦ Fin.ext (by
      simpa using congrArg Fin.val (ancs.injective h))⟩) (fun i j ↦ hdisj i ⟨j.1, by omega⟩)
    omega

theorem eval_compLadderClean_ket {N n r : ℕ} (reg : Fin n ↪ Fin N) (K : ℕ)
    (hr : r + 1 < n) (ancs : Fin (r + 1) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (r + 1), x (ancs j) = false) :
    Circuit.eval (compLadderClean reg K hr ancs hdisj) (ket x) =
      ket (fun w ↦
        if h : ∃ j : Fin (r + 1), ancs j = w then compBit reg K h.choose.1 x else x w) := by
  induction r with
  | zero =>
    unfold compLadderClean
    split_ifs with hk0
    · simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
      congr 1; funext w
      by_cases hw : w = ancs ⟨0, by omega⟩
      · subst hw
        have hex : ∃ j : Fin 1, ancs j = ancs ⟨0, by omega⟩ := ⟨⟨0, by omega⟩, rfl⟩
        rw [dite_eq_left hex, Function.update_self, hanc ⟨0, by omega⟩, Bool.false_xor]
        have hch : hex.choose = ⟨0, by omega⟩ := ancs.injective hex.choose_spec
        rw [hch, compBit_zero (by omega), ite_eq_left hk0]
      · rw [Function.update_of_ne hw, dite_eq_right]
        rintro ⟨j, rfl⟩; exact hw (congrArg ancs (Fin.ext (by have := j.2; omega)))
    · simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket]
      congr 1; funext w
      by_cases hw : w = ancs ⟨0, by omega⟩
      · subst hw
        have hex : ∃ j : Fin 1, ancs j = ancs ⟨0, by omega⟩ := ⟨⟨0, by omega⟩, rfl⟩
        rw [dite_eq_left hex, Function.update_self, hanc ⟨0, by omega⟩]
        have hch : hex.choose = ⟨0, by omega⟩ := ancs.injective hex.choose_spec
        rw [hch, compBit_zero (by omega), ite_eq_right hk0]; rfl
      · rw [Function.update_of_ne hw, dite_eq_right]
        rintro ⟨j, rfl⟩; exact hw (congrArg ancs (Fin.ext (by have := j.2; omega)))
  | succ r ih =>
    unfold compLadderClean
    set ancs' : Fin (r + 1) ↪ Fin N :=
      ⟨fun j ↦ ancs ⟨j.1, by omega⟩, fun i j h ↦ Fin.ext (by
        simpa using congrArg Fin.val (ancs.injective h))⟩
    rw [Circuit.eval_append, ih (by omega) ancs' (fun i j ↦ hdisj i ⟨j.1, by omega⟩)
      (fun j ↦ hanc ⟨j.1, by omega⟩), eval_andOrToffoli_ket]
    congr 1; funext w
    set aTop : Fin N := ancs ⟨r + 1, by omega⟩
    set aPrev : Fin N := ancs ⟨r, by omega⟩
    set rBit : Fin N := reg ⟨r + 1, by omega⟩
    by_cases hw : w = aTop
    · subst hw
      have hex : ∃ j : Fin (r + 2), ancs j = aTop := ⟨⟨r + 1, by omega⟩, rfl⟩
      rw [dite_eq_left hex, Function.update_self]
      have hch : hex.choose = ⟨r + 1, by omega⟩ := ancs.injective hex.choose_spec
      rw [hch]
      have hnot_top : ¬∃ j : Fin (r + 1), ancs' j = aTop := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val (ancs.injective hj); dsimp [ancs'] at this; omega
      have hnot_r : ¬∃ j : Fin (r + 1), ancs' j = rBit := by
        rintro ⟨j, hj⟩; exact hdisj ⟨r + 1, by omega⟩ ⟨j.1, by omega⟩ hj.symm
      have hex_p : ∃ j : Fin (r + 1), ancs' j = aPrev := ⟨⟨r, by omega⟩, rfl⟩
      have hch_p : hex_p.choose = ⟨r, by omega⟩ := by
        ext; simpa [ancs'] using congrArg Fin.val (ancs.injective hex_p.choose_spec)
      rw [dite_eq_right hnot_top, dite_eq_right hnot_r, dite_eq_left hex_p, hch_p,
        hanc ⟨r + 1, by omega⟩, Bool.false_xor, compBit_succ (by omega)]
    · rw [Function.update_of_ne hw]
      by_cases hex : ∃ j : Fin (r + 2), ancs j = w
      · rw [dite_eq_left hex]
        have hlt : hex.choose.1 < r + 1 := by
          by_contra hge
          have hbound := hex.choose.2
          have heq : hex.choose = ⟨r + 1, by omega⟩ := Fin.ext (show hex.choose.1 = r + 1 by omega)
          exact hw (hex.choose_spec.symm.trans (congrArg ancs heq))
        have hex' : ∃ j : Fin (r + 1), ancs' j = w := ⟨⟨hex.choose.1, hlt⟩, hex.choose_spec⟩
        rw [dite_eq_left hex']
        have hch' : hex'.choose.1 = hex.choose.1 := by
          have := ancs.injective (hex'.choose_spec.trans hex.choose_spec.symm)
          simpa [ancs'] using congrArg Fin.val this
        rw [hch']
      · rw [dite_eq_right hex, dite_eq_right]
        rintro ⟨j, rfl⟩; exact hex ⟨⟨j.1, by omega⟩, rfl⟩

/-- Appendix E Quantum Comparator `U_c^K` (`main.tex:676-693`): for any `n ≥ 1` and threshold
`K : ℕ`, computes `c ↦ c ^^ decide (K ≤ bitsToNat (x ∘ reg))` using `n - 1` strict pure
ancillas, `≤ 16n + 34` single-qubit gates (in fact `≤ 16n - 22` for `n ≥ 2`), and
`≤ 12n - 4` CNOTs (in fact `≤ 12n - 16` for `n ≥ 2`). -/
noncomputable def comparatorCircuit {N n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    Circuit N :=
  if h0 : K = 0 then [placeOne Gate.not c]
  else if hbig : 2 ^ n ≤ K then []
  else
    match n, hn, reg, ancs, hc, hdisj, hca with
    | 1, _, reg, _, hc, _, _ => [placeCnot (reg ⟨0, by omega⟩) c (hc ⟨0, by omega⟩)]
    | n + 2, _, reg, ancs, hc, hdisj, hca =>
        let fwd := compLadderClean reg K (r := n) (by omega) ancs hdisj
        let mid := andOrToffoli (Nat.testBit K (n + 1))
          (reg ⟨n + 1, by omega⟩) (ancs ⟨n, by omega⟩) c
          (hdisj ⟨n + 1, by omega⟩ ⟨n, by omega⟩) (hc ⟨n + 1, by omega⟩) (hca ⟨n, by omega⟩)
        fwd ++ mid ++ adjointCircuit fwd

theorem isOver_elementary_comparatorCircuit {N n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    (comparatorCircuit hn K reg c ancs hc hdisj hca).IsOver elementaryGateSet := by
  unfold comparatorCircuit
  split_ifs
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  · intro g hg; cases hg
  · match n, hn with
    | 1, _ =>
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact placeCnot_mem_elementary _ _ _
    | n + 2, _ =>
      have hfwd := isOver_elementary_compLadderClean reg K (r := n) (by omega) ancs hdisj
      exact isOver_append
        (isOver_append hfwd (isOver_elementary_andOrToffoli _ _ _ _ _ _ _))
        (isOver_elementary_adjointCircuit hfwd)

theorem oneQubitCount_comparatorCircuit_le {N n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    oneQubitCount (comparatorCircuit hn K reg c ancs hc hdisj hca) ≤ 16 * n + 34 := by
  unfold comparatorCircuit
  split_ifs
  · simp
  · simp
  · match n, hn with
    | 1, _ => simp
    | n + 2, _ =>
      rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_adjointCircuit,
        oneQubitCount_andOrToffoli]
      have hle := oneQubitCount_compLadderClean_le reg K (r := n) (by omega) ancs hdisj
      omega

theorem cnotCount_comparatorCircuit_le {N n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    cnotCount (comparatorCircuit hn K reg c ancs hc hdisj hca) ≤ 12 * n - 4 := by
  unfold comparatorCircuit
  split_ifs
  · simp
  · simp
  · match n, hn with
    | 1, _ => simp
    | n + 2, _ =>
      rw [cnotCount_append, cnotCount_append, cnotCount_adjointCircuit,
        cnotCount_andOrToffoli]
      have hle := cnotCount_compLadderClean_le reg K (r := n) (by omega) ancs hdisj
      omega

theorem eval_comparatorCircuit_ket {N n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (n - 1), x (ancs j) = false) :
    Circuit.eval (comparatorCircuit hn K reg c ancs hc hdisj hca) (ket x) =
      ket (Function.update x c (x c ^^ decide (K ≤ bitsToNat (x ∘ reg)))) := by
  unfold comparatorCircuit
  split_ifs with h0 hbig
  · subst h0
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket, Nat.zero_le,
      decide_true, Bool.xor_true]
  · have hlt : bitsToNat (x ∘ reg) < K := lt_of_lt_of_le (bitsToNat_lt _) hbig
    simp only [Circuit.eval_nil, decide_eq_false (not_le.mpr hlt), Bool.xor_false,
      Function.update_eq_self]
  · match n, hn with
    | 1, _ =>
      have hK1 : K = 1 := by omega
      subst hK1
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
      congr 1; funext w
      by_cases hw : w = c
      · subst hw
        rw [Function.update_self, Function.update_self, bitsToNat_eq_sum]
        simp only [Fin.sum_univ_one, Function.comp_apply, Fin.val_zero, pow_zero]
        rw [show (⟨0, by omega⟩ : Fin 1) = 0 from rfl]
        cases x (reg 0) <;> simp
      · simp [Function.update_of_ne hw]
    | n + 2, _ =>
      set fwd := compLadderClean reg K (r := n) (by omega) ancs hdisj
      rw [Circuit.eval_append, Circuit.eval_append,
        eval_compLadderClean_ket reg K (r := n) (by omega) ancs hdisj x hanc,
        eval_andOrToffoli_ket]
      have hcomp_full :
          compBit reg K (n + 1) x = decide (K ≤ bitsToNat (x ∘ reg)) := by
        simp only [compBit]
        rw [bitsToNat_eq_sum]
        have hmod : K % 2 ^ (n + 2) = K := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsum_eq :
            (∑ i : Fin (n + 2), if i.1 ≤ n + 1 then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
              ∑ i : Fin (n + 2), if (x ∘ reg) i then 2 ^ (i : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ite_eq_left (by have := i.2; omega : i.1 ≤ n + 1), Function.comp_apply]
        rw [hsum_eq]
      set x' : Fin N → Bool :=
        Function.update x c (x c ^^ decide (K ≤ bitsToNat (x ∘ reg)))
      have hanc' : ∀ j : Fin (n + 1), x' (ancs j) = false := fun j ↦ by
        dsimp [x']; rw [Function.update_of_ne (hca j)]; exact hanc j
      have hcb_upd : ∀ j, compBit reg K j x' = compBit reg K j x := fun j ↦ by
        simp only [compBit]
        have hsum_eq :
            (∑ i : Fin (n + 2), if i.1 ≤ j then (if x' (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
              ∑ i : Fin (n + 2), if i.1 ≤ j then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxi : x' (reg i) = x (reg i) := Function.update_of_ne (hc i) _ x
          rw [hxi]
        rw [hsum_eq]
      have hnot_c : ¬∃ j : Fin (n + 1), ancs j = c := fun ⟨j, hj⟩ ↦ hca j hj
      have hnot_r : ¬∃ j : Fin (n + 1), ancs j = reg ⟨n + 1, by omega⟩ :=
        fun ⟨j, hj⟩ ↦ hdisj ⟨n + 1, by omega⟩ j hj.symm
      have hex_n : ∃ j : Fin (n + 1), ancs j = ancs ⟨n, by omega⟩ := ⟨⟨n, by omega⟩, rfl⟩
      have hch_n : hex_n.choose = ⟨n, by omega⟩ := ancs.injective hex_n.choose_spec
      have heq_mid :
          (Function.update
            (fun w ↦ if h : ∃ j : Fin (n + 1), ancs j = w then compBit reg K h.choose.1 x else x w)
            c
            ((if h : ∃ j : Fin (n + 1), ancs j = c then compBit reg K h.choose.1 x else x c) ^^
              if Nat.testBit K (n + 1) then
                (if h : ∃ j : Fin (n + 1), ancs j = reg ⟨n + 1, by omega⟩ then
                  compBit reg K h.choose.1 x else x (reg ⟨n + 1, by omega⟩)) &&
                (if h : ∃ j : Fin (n + 1), ancs j = ancs ⟨n, by omega⟩ then
                  compBit reg K h.choose.1 x else x (ancs ⟨n, by omega⟩))
              else
                (if h : ∃ j : Fin (n + 1), ancs j = reg ⟨n + 1, by omega⟩ then
                  compBit reg K h.choose.1 x else x (reg ⟨n + 1, by omega⟩)) ||
                (if h : ∃ j : Fin (n + 1), ancs j = ancs ⟨n, by omega⟩ then
                  compBit reg K h.choose.1 x else x (ancs ⟨n, by omega⟩)))) =
          (fun w ↦ if h : ∃ j : Fin (n + 1), ancs j = w then compBit reg K h.choose.1 x'
            else x' w) := by
        funext w
        by_cases hwc : w = c
        · subst hwc
          rw [Function.update_self, dite_eq_right hnot_c, dite_eq_right hnot_c,
            dite_eq_right hnot_r, dite_eq_left hex_n,
            hch_n, ← compBit_succ (by omega), hcomp_full]
          simp [x']
        · rw [Function.update_of_ne hwc]
          by_cases hex : ∃ j : Fin (n + 1), ancs j = w
          · rw [dite_eq_left hex, dite_eq_left hex, hcb_upd]
          · rw [dite_eq_right hex, dite_eq_right hex]; dsimp [x']; rw [Function.update_of_ne hwc]
      rw [heq_mid, ← eval_compLadderClean_ket reg K (r := n) (by omega) ancs hdisj x' hanc',
        eval_adjointCircuit_eval]

/-! ### Compact Quantum Comparator (`n - 3` clean ancillas + `1` dirty ancilla for `n ≥ 3`) -/

private def compTakeEmb {N m : ℕ} (e : Fin (m + 1) ↪ Fin N) : Fin m ↪ Fin N where
  toFun j := e ⟨j.1, by omega⟩
  inj' i j h := Fin.ext (by
    have hv := congrArg Fin.val (e.injective h); dsimp only at hv; exact hv)

private theorem compDisj_take {N n m : ℕ} {reg : Fin n ↪ Fin N} {e : Fin (m + 1) ↪ Fin N}
    (h : ∀ i j, reg i ≠ e j) : ∀ i j, reg i ≠ compTakeEmb e j :=
  fun i j ↦ h i ⟨j.1, by omega⟩

private theorem compNe_take {N m : ℕ} {d : Fin N} {e : Fin (m + 1) ↪ Fin N}
    (h : ∀ j, d ≠ e j) : ∀ j, d ≠ compTakeEmb e j :=
  fun j ↦ h ⟨j.1, by omega⟩

/-- Flips `t` by `compBit reg K 1 x` using `0` ancillas (`≤ 8` 1q, `≤ 6` CNOTs). -/
private noncomputable def compBit1Circuit {N n : ℕ} (hn : 2 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, reg i ≠ t) : Circuit N :=
  if Nat.testBit K 0 then
    andOrToffoli (Nat.testBit K 1) (reg ⟨1, by omega⟩) (reg ⟨0, by omega⟩) t
      (fun h ↦ by have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; omega)
      (ht ⟨1, by omega⟩) (ht ⟨0, by omega⟩)
  else if Nat.testBit K 1 then
    [placeCnot (reg ⟨1, by omega⟩) t (ht ⟨1, by omega⟩)]
  else
    [placeOne Gate.not t]

private theorem isOver_elementary_compBit1Circuit {N n : ℕ} (hn : 2 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, reg i ≠ t) :
    (compBit1Circuit hn K reg t ht).IsOver elementaryGateSet := by
  unfold compBit1Circuit
  split_ifs
  · exact isOver_elementary_andOrToffoli _ _ _ _ _ _ _
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact placeCnot_mem_elementary _ _ _
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact placeOne_mem_elementary _ _

private theorem oneQubitCount_compBit1Circuit_le {N n : ℕ} (hn : 2 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, reg i ≠ t) :
    oneQubitCount (compBit1Circuit hn K reg t ht) ≤ 8 := by
  unfold compBit1Circuit
  split_ifs
  · rw [oneQubitCount_andOrToffoli]
  · simp
  · simp

private theorem cnotCount_compBit1Circuit_le {N n : ℕ} (hn : 2 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, reg i ≠ t) :
    cnotCount (compBit1Circuit hn K reg t ht) ≤ 6 := by
  unfold compBit1Circuit
  split_ifs
  · rw [cnotCount_andOrToffoli]
  · simp
  · simp

private theorem compBit_update_outside {N n : ℕ} (reg : Fin n ↪ Fin N) (K j : ℕ)
    (w : Fin N) (hw : ∀ i, reg i ≠ w) (x : Fin N → Bool) (v : Bool) :
    compBit reg K j (Function.update x w v) = compBit reg K j x := by
  simp only [compBit]
  have hsum :
      (∑ i : Fin n, if i.1 ≤ j then
        (if Function.update x w v (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
      ∑ i : Fin n, if i.1 ≤ j then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne (hw i)]
  rw [hsum]

private theorem eval_compBit1Circuit_ket {N n : ℕ} (hn : 2 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, reg i ≠ t) (x : Fin N → Bool) :
    Circuit.eval (compBit1Circuit hn K reg t ht) (ket x) =
      ket (Function.update x t (x t ^^ compBit reg K 1 x)) := by
  have hcb1 : compBit reg K 1 x =
      if Nat.testBit K 1 then
        x (reg ⟨1, by omega⟩) && (if Nat.testBit K 0 then x (reg ⟨0, by omega⟩) else true)
      else
        x (reg ⟨1, by omega⟩) || (if Nat.testBit K 0 then x (reg ⟨0, by omega⟩) else true) := by
    rw [compBit_succ (j := 0) (by omega), compBit_zero (by omega)]
  unfold compBit1Circuit
  split_ifs with hk0 hk1
  · rw [eval_andOrToffoli_ket, hcb1, ite_eq_left hk0]
  · rw [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket, hcb1,
      ite_eq_right hk0, ite_eq_left hk1, Bool.and_true]
  · rw [Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket, hcb1,
      ite_eq_right hk0, ite_eq_right hk1, Bool.or_true, Bool.xor_true]

/-- Flips `t` by `compBit reg K 2 x` while borrowing `1` dirty ancilla `d` (restored to its exact
arbitrary initial bit `x d`). Uses `0` clean ancillas, `≤ 32` 1q gates, `≤ 25` CNOTs. -/
private noncomputable def compBit2DirtyCircuit {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (d t : Fin N)
    (hd : ∀ i, reg i ≠ d) (ht : ∀ i, reg i ≠ t) (hdt : d ≠ t) : Circuit N :=
  let r2 := reg ⟨2, by omega⟩
  let pre : Circuit N := if Nat.testBit K 2 then [] else [placeCnot r2 t (ht ⟨2, by omega⟩)]
  let g := genToffoliCircuit (Nat.testBit K 2) true false r2 d t
    (hd ⟨2, by omega⟩) (ht ⟨2, by omega⟩) hdt
  let c1 := compBit1Circuit (by omega) K reg d hd
  pre ++ g ++ c1 ++ g ++ c1

private theorem isOver_elementary_compBit2DirtyCircuit {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (d t : Fin N)
    (hd : ∀ i, reg i ≠ d) (ht : ∀ i, reg i ≠ t) (hdt : d ≠ t) :
    (compBit2DirtyCircuit hn K reg d t hd ht hdt).IsOver elementaryGateSet := by
  unfold compBit2DirtyCircuit
  have hpre : Circuit.IsOver elementaryGateSet (if Nat.testBit K 2 then ([] : Circuit N)
      else [placeCnot (reg ⟨2, by omega⟩) t (ht ⟨2, by omega⟩)]) := by
    split_ifs
    · intro g hg; cases hg
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact placeCnot_mem_elementary _ _ _
  have hg := isOver_elementary_genToffoliCircuit (Nat.testBit K 2) true false
    (reg ⟨2, by omega⟩) d t (hd ⟨2, by omega⟩) (ht ⟨2, by omega⟩) hdt
  have hc1 := isOver_elementary_compBit1Circuit (by omega) K reg d hd
  exact isOver_append (isOver_append (isOver_append (isOver_append hpre hg) hc1) hg) hc1

private theorem oneQubitCount_compBit2DirtyCircuit_le {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (d t : Fin N)
    (hd : ∀ i, reg i ≠ d) (ht : ∀ i, reg i ≠ t) (hdt : d ≠ t) :
    oneQubitCount (compBit2DirtyCircuit hn K reg d t hd ht hdt) ≤ 32 := by
  unfold compBit2DirtyCircuit
  simp only [oneQubitCount_append, oneQubitCount_genToffoliCircuit]
  have hpre : oneQubitCount (if Nat.testBit K 2 then ([] : Circuit N)
      else [placeCnot (reg ⟨2, by omega⟩) t (ht ⟨2, by omega⟩)]) = 0 := by
    split_ifs <;> simp
  have hc1 := oneQubitCount_compBit1Circuit_le (by omega) K reg d hd
  omega

private theorem cnotCount_compBit2DirtyCircuit_le {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (d t : Fin N)
    (hd : ∀ i, reg i ≠ d) (ht : ∀ i, reg i ≠ t) (hdt : d ≠ t) :
    cnotCount (compBit2DirtyCircuit hn K reg d t hd ht hdt) ≤ 25 := by
  unfold compBit2DirtyCircuit
  simp only [cnotCount_append, cnotCount_genToffoliCircuit]
  have hpre : cnotCount (if Nat.testBit K 2 then ([] : Circuit N)
      else [placeCnot (reg ⟨2, by omega⟩) t (ht ⟨2, by omega⟩)]) ≤ 1 := by
    split_ifs <;> simp
  have hc1 := cnotCount_compBit1Circuit_le (by omega) K reg d hd
  omega

private theorem eval_compBit2DirtyCircuit_ket {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (d t : Fin N)
    (hd : ∀ i, reg i ≠ d) (ht : ∀ i, reg i ≠ t) (hdt : d ≠ t) (x : Fin N → Bool) :
    Circuit.eval (compBit2DirtyCircuit hn K reg d t hd ht hdt) (ket x) =
      ket (Function.update x t (x t ^^ compBit reg K 2 x)) := by
  unfold compBit2DirtyCircuit
  have hpre_eval : Circuit.eval (if Nat.testBit K 2 then ([] : Circuit N)
      else [placeCnot (reg ⟨2, by omega⟩) t (ht ⟨2, by omega⟩)]) (ket x) =
      ket (Function.update x t
        (if Nat.testBit K 2 then x t else x t ^^ x (reg ⟨2, by omega⟩))) := by
    split_ifs with hk2
    · simp only [Circuit.eval_nil, Function.update_eq_self]
    · simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    hpre_eval, eval_genToffoliCircuit_ket, eval_compBit1Circuit_ket,
    eval_genToffoliCircuit_ket, eval_compBit1Circuit_ket]
  rw [compBit_update_outside reg K 1 t ht, compBit_update_outside reg K 1 t ht,
    compBit_update_outside reg K 1 t ht, compBit_update_outside reg K 1 d hd,
    compBit_update_outside reg K 1 t ht, compBit_update_outside reg K 1 t ht,
    compBit_succ (j := 1) (by omega)]
  have hr2t : reg ⟨2, by omega⟩ ≠ t := ht ⟨2, by omega⟩
  have hr2d : reg ⟨2, by omega⟩ ≠ d := hd ⟨2, by omega⟩
  congr 1; funext w
  by_cases hwd : w = d
  · subst hwd
    simp only [Function.update_self, Function.update_of_ne hdt,
      Function.update_of_ne hdt.symm]
    cases x w <;> cases compBit reg K 1 x <;> rfl
  · rw [Function.update_of_ne hwd]
    by_cases hwt : w = t
    · subst hwt
      simp only [Function.update_self, Function.update_of_ne hdt,
        Function.update_of_ne hdt.symm, Function.update_of_ne hr2t,
        Function.update_of_ne hr2d, beq_true, Bool.xor_false]
      cases Nat.testBit K 2 <;> cases x w <;> cases x (reg ⟨2, by omega⟩) <;> cases x d <;>
        cases compBit reg K 1 x <;> rfl
    · simp only [Function.update_of_ne hwt, Function.update_of_ne hwd]

/-- Compact forward comparator ladder (`n ≥ 3`): computes `compBit reg K 2 .. compBit reg K (r+2)`
into `r + 1` clean ancillas `ancs 0 .. ancs r` while borrowing `1` dirty ancilla `d` (restored). -/
private noncomputable def compLadderCompact {N n : ℕ} (hn : 3 ≤ n) (reg : Fin n ↪ Fin N)
    (K : ℕ) (d : Fin N) (hd : ∀ i, reg i ≠ d) :
    ∀ {r : ℕ}, r + 3 < n → (ancs : Fin (r + 1) ↪ Fin N) →
      (∀ i j, reg i ≠ ancs j) → (∀ j, d ≠ ancs j) → Circuit N
  | 0, _, ancs, hdisj, hda =>
      compBit2DirtyCircuit hn K reg d (ancs ⟨0, by omega⟩) hd
        (fun i ↦ hdisj i ⟨0, by omega⟩) (hda ⟨0, by omega⟩)
  | r + 1, hr, ancs, hdisj, hda =>
      compLadderCompact hn reg K d hd (by omega) (compTakeEmb ancs)
        (compDisj_take hdisj) (compNe_take hda) ++
      andOrToffoli (Nat.testBit K (r + 3))
        (reg ⟨r + 3, by omega⟩) (ancs ⟨r, by omega⟩) (ancs ⟨r + 1, by omega⟩)
        (hdisj ⟨r + 3, by omega⟩ ⟨r, by omega⟩)
        (hdisj ⟨r + 3, by omega⟩ ⟨r + 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val (ancs.injective h); dsimp only at this; omega)

private theorem isOver_elementary_compLadderCompact {N n r : ℕ} (hn : 3 ≤ n)
    (reg : Fin n ↪ Fin N) (K : ℕ) (d : Fin N) (hd : ∀ i, reg i ≠ d)
    (hr : r + 3 < n) (ancs : Fin (r + 1) ↪ Fin N)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hda : ∀ j, d ≠ ancs j) :
    (compLadderCompact hn reg K d hd hr ancs hdisj hda).IsOver elementaryGateSet := by
  induction r with
  | zero => exact isOver_elementary_compBit2DirtyCircuit hn K reg d _ hd _ _
  | succ r ih =>
    unfold compLadderCompact
    exact isOver_append (ih (by omega) _ _ _) (isOver_elementary_andOrToffoli _ _ _ _ _ _ _)

private theorem oneQubitCount_compLadderCompact_le {N n r : ℕ} (hn : 3 ≤ n)
    (reg : Fin n ↪ Fin N) (K : ℕ) (d : Fin N) (hd : ∀ i, reg i ≠ d)
    (hr : r + 3 < n) (ancs : Fin (r + 1) ↪ Fin N)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hda : ∀ j, d ≠ ancs j) :
    oneQubitCount (compLadderCompact hn reg K d hd hr ancs hdisj hda) ≤ 8 * r + 32 := by
  induction r with
  | zero =>
    unfold compLadderCompact
    have := oneQubitCount_compBit2DirtyCircuit_le hn K reg d (ancs ⟨0, by omega⟩) hd
      (fun i ↦ hdisj i ⟨0, by omega⟩) (hda ⟨0, by omega⟩)
    omega
  | succ r ih =>
    unfold compLadderCompact
    rw [oneQubitCount_append, oneQubitCount_andOrToffoli]
    have := ih (by omega) (compTakeEmb ancs) (compDisj_take hdisj) (compNe_take hda)
    omega

private theorem cnotCount_compLadderCompact_le {N n r : ℕ} (hn : 3 ≤ n)
    (reg : Fin n ↪ Fin N) (K : ℕ) (d : Fin N) (hd : ∀ i, reg i ≠ d)
    (hr : r + 3 < n) (ancs : Fin (r + 1) ↪ Fin N)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hda : ∀ j, d ≠ ancs j) :
    cnotCount (compLadderCompact hn reg K d hd hr ancs hdisj hda) ≤ 6 * r + 25 := by
  induction r with
  | zero =>
    unfold compLadderCompact
    have := cnotCount_compBit2DirtyCircuit_le hn K reg d (ancs ⟨0, by omega⟩) hd
      (fun i ↦ hdisj i ⟨0, by omega⟩) (hda ⟨0, by omega⟩)
    omega
  | succ r ih =>
    unfold compLadderCompact
    rw [cnotCount_append, cnotCount_andOrToffoli]
    have := ih (by omega) (compTakeEmb ancs) (compDisj_take hdisj) (compNe_take hda)
    omega

private theorem eval_compLadderCompact_ket {N n r : ℕ} (hn : 3 ≤ n)
    (reg : Fin n ↪ Fin N) (K : ℕ) (d : Fin N) (hd : ∀ i, reg i ≠ d)
    (hr : r + 3 < n) (ancs : Fin (r + 1) ↪ Fin N)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hda : ∀ j, d ≠ ancs j)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (r + 1), x (ancs j) = false) :
    Circuit.eval (compLadderCompact hn reg K d hd hr ancs hdisj hda) (ket x) =
      ket (fun w ↦
        if h : ∃ j : Fin (r + 1), ancs j = w then
          compBit reg K (h.choose.1 + 2) x
        else x w) := by
  induction r with
  | zero =>
    unfold compLadderCompact
    rw [eval_compBit2DirtyCircuit_ket]
    congr 1; funext w
    by_cases hw : w = ancs ⟨0, by omega⟩
    · subst hw
      have hex : ∃ j : Fin 1, ancs j = ancs ⟨0, by omega⟩ := ⟨⟨0, by omega⟩, rfl⟩
      rw [dite_eq_left hex, Function.update_self, hanc ⟨0, by omega⟩, Bool.false_xor]
      have hch : hex.choose = ⟨0, by omega⟩ := ancs.injective hex.choose_spec
      rw [hch]
    · rw [Function.update_of_ne hw, dite_eq_right]
      rintro ⟨j, rfl⟩; exact hw (congrArg ancs (Fin.ext (by have := j.2; omega)))
  | succ r ih =>
    unfold compLadderCompact
    set ancs' := compTakeEmb ancs
    rw [Circuit.eval_append, ih (by omega) ancs' (compDisj_take hdisj) (compNe_take hda)
      (fun j ↦ hanc ⟨j.1, by omega⟩), eval_andOrToffoli_ket]
    congr 1; funext w
    set aTop : Fin N := ancs ⟨r + 1, by omega⟩
    set aPrev : Fin N := ancs ⟨r, by omega⟩
    set rBit : Fin N := reg ⟨r + 3, by omega⟩
    by_cases hw : w = aTop
    · subst hw
      have hex : ∃ j : Fin (r + 2), ancs j = aTop := ⟨⟨r + 1, by omega⟩, rfl⟩
      rw [dite_eq_left hex, Function.update_self]
      have hch : hex.choose = ⟨r + 1, by omega⟩ := ancs.injective hex.choose_spec
      rw [hch]
      have hnot_top : ¬∃ j : Fin (r + 1), ancs' j = aTop := by
        rintro ⟨j, hj⟩; have hv := congrArg Fin.val (ancs.injective hj)
        dsimp [ancs', compTakeEmb] at hv; omega
      have hnot_r : ¬∃ j : Fin (r + 1), ancs' j = rBit := by
        rintro ⟨j, hj⟩; exact hdisj ⟨r + 3, by omega⟩ ⟨j.1, by omega⟩ hj.symm
      have hex_p : ∃ j : Fin (r + 1), ancs' j = aPrev := ⟨⟨r, by omega⟩, rfl⟩
      have hch_p : hex_p.choose = ⟨r, by omega⟩ := by
        ext; simpa [ancs', compTakeEmb] using congrArg Fin.val (ancs.injective hex_p.choose_spec)
      rw [dite_eq_right hnot_top, dite_eq_right hnot_r, dite_eq_left hex_p, hch_p,
        hanc ⟨r + 1, by omega⟩, Bool.false_xor]
      simpa only [show r + 1 + 2 = (r + 2) + 1 by omega] using
        (compBit_succ (j := r + 2) (by omega) reg K x).symm
    · rw [Function.update_of_ne hw]
      by_cases hex : ∃ j : Fin (r + 2), ancs j = w
      · rw [dite_eq_left hex]
        have hlt : hex.choose.1 < r + 1 := by
          by_contra hge
          have hbound := hex.choose.2
          have heq : hex.choose = ⟨r + 1, by omega⟩ :=
            Fin.ext (show hex.choose.1 = r + 1 by omega)
          exact hw (hex.choose_spec.symm.trans (congrArg ancs heq))
        have hex' : ∃ j : Fin (r + 1), ancs' j = w := ⟨⟨hex.choose.1, hlt⟩, hex.choose_spec⟩
        rw [dite_eq_left hex']
        have hch' : hex'.choose.1 = hex.choose.1 := by
          have := ancs.injective (hex'.choose_spec.trans hex.choose_spec.symm)
          simpa [ancs', compTakeEmb] using congrArg Fin.val this
        rw [hch']
      · rw [dite_eq_right hex, dite_eq_right]
        rintro ⟨j, rfl⟩; exact hex ⟨⟨j.1, by omega⟩, rfl⟩

private noncomputable def compactComparatorBody {N : ℕ} :
    ∀ {n : ℕ}, 3 ≤ n → ℕ → (reg : Fin n ↪ Fin N) → (c d : Fin N) → (ancs : Fin (n - 3) ↪ Fin N) →
      (∀ i, reg i ≠ c) → (∀ i, reg i ≠ d) → d ≠ c →
      (∀ i j, reg i ≠ ancs j) → (∀ j, ancs j ≠ c) → (∀ j, d ≠ ancs j) → Circuit N
  | 3, hn, K, reg, c, d, _, hc, hd, hcd, _, _, _ =>
      compBit2DirtyCircuit hn K reg d c hd hc hcd
  | m + 4, hn, K, reg, c, d, ancs, hc, hd, _, hdisj, hca, hda =>
      let fwd := compLadderCompact hn reg K d hd (r := m) (by omega) ancs hdisj hda
      let mid := andOrToffoli (Nat.testBit K (m + 3))
        (reg ⟨m + 3, by omega⟩) (ancs ⟨m, by omega⟩) c
        (hdisj ⟨m + 3, by omega⟩ ⟨m, by omega⟩) (hc ⟨m + 3, by omega⟩) (hca ⟨m, by omega⟩)
      fwd ++ mid ++ adjointCircuit fwd

/-- Compact quantum comparator for `n ≥ 3`: flips indicator `c` iff `K ≤ bitsToNat (x ∘ reg)`
using ONLY `n - 3` clean ancillas `ancs` and `1` dirty ancilla `d` (which may start in any
arbitrary state and is restored identically), in `≤ 16n + 10` single-qubit gates and
`≤ 12n + 8` CNOTs. Enables Theorem 2 / Theorem 8's `2n - 1` ancilla bound for all `n ≥ 3`. -/
noncomputable def compactComparatorCircuit {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    Circuit N :=
  if K = 0 then [placeOne Gate.not c]
  else if 2 ^ n ≤ K then []
  else compactComparatorBody hn K reg c d ancs hc hd hcd hdisj hca hda

theorem isOver_elementary_compactComparatorCircuit {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    (compactComparatorCircuit hn K reg c d ancs hc hd hcd hdisj hca hda).IsOver
      elementaryGateSet := by
  unfold compactComparatorCircuit
  split_ifs
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  · intro g hg; cases hg
  · match n, hn with
    | 3, hn => exact isOver_elementary_compBit2DirtyCircuit hn K reg d c hd hc hcd
    | m + 4, hn =>
      unfold compactComparatorBody
      have hfwd := isOver_elementary_compLadderCompact hn reg K d hd (r := m) (by omega)
        ancs hdisj hda
      exact isOver_append
        (isOver_append hfwd (isOver_elementary_andOrToffoli _ _ _ _ _ _ _))
        (isOver_elementary_adjointCircuit hfwd)

theorem oneQubitCount_compactComparatorCircuit_le {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    oneQubitCount (compactComparatorCircuit hn K reg c d ancs hc hd hcd hdisj hca hda) ≤
      16 * n + 10 := by
  unfold compactComparatorCircuit
  split_ifs
  · simp
  · simp
  · match n, hn with
    | 3, hn =>
      dsimp only [compactComparatorBody]
      have := oneQubitCount_compBit2DirtyCircuit_le hn K reg d c hd hc hcd
      omega
    | m + 4, hn =>
      dsimp only [compactComparatorBody]
      rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_adjointCircuit,
        oneQubitCount_andOrToffoli]
      have hle := oneQubitCount_compLadderCompact_le hn reg K d hd (r := m) (by omega)
        ancs hdisj hda
      omega

theorem cnotCount_compactComparatorCircuit_le {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    cnotCount (compactComparatorCircuit hn K reg c d ancs hc hd hcd hdisj hca hda) ≤
      12 * n + 8 := by
  unfold compactComparatorCircuit
  split_ifs
  · simp
  · simp
  · match n, hn with
    | 3, hn =>
      dsimp only [compactComparatorBody]
      have := cnotCount_compBit2DirtyCircuit_le hn K reg d c hd hc hcd
      omega
    | m + 4, hn =>
      dsimp only [compactComparatorBody]
      rw [cnotCount_append, cnotCount_append, cnotCount_adjointCircuit,
        cnotCount_andOrToffoli]
      have hle := cnotCount_compLadderCompact_le hn reg K d hd (r := m) (by omega)
        ancs hdisj hda
      omega

private theorem compBit_full {N n : ℕ} (hn : 1 ≤ n) {K : ℕ} (hK : K < 2 ^ n)
    (reg : Fin n ↪ Fin N) (x : Fin N → Bool) :
    compBit reg K (n - 1) x = decide (K ≤ bitsToNat (x ∘ reg)) := by
  simp only [compBit]
  rw [bitsToNat_eq_sum, show n - 1 + 1 = n by omega, Nat.mod_eq_of_lt hK]
  have hsum_eq :
      (∑ i : Fin n, if i.1 ≤ n - 1 then (if x (reg i) then 2 ^ (i : ℕ) else 0) else 0) =
        ∑ i : Fin n, if (x ∘ reg) i then 2 ^ (i : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (by have := i.2; omega : i.1 ≤ n - 1), Function.comp_apply]
  rw [hsum_eq]

theorem eval_compactComparatorCircuit_ket {N n : ℕ} (hn : 3 ≤ n) (K : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (n - 3), x (ancs j) = false) :
    Circuit.eval (compactComparatorCircuit hn K reg c d ancs hc hd hcd hdisj hca hda) (ket x) =
      ket (Function.update x c (x c ^^ decide (K ≤ bitsToNat (x ∘ reg)))) := by
  unfold compactComparatorCircuit
  split_ifs with h0 hbig
  · subst h0
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket, Nat.zero_le,
      decide_true, Bool.xor_true]
  · have hlt : bitsToNat (x ∘ reg) < K := lt_of_lt_of_le (bitsToNat_lt _) hbig
    simp only [Circuit.eval_nil, decide_eq_false (not_le.mpr hlt), Bool.xor_false,
      Function.update_eq_self]
  · match n, hn with
    | 3, hn =>
      unfold compactComparatorBody
      rw [eval_compBit2DirtyCircuit_ket, show (2 : ℕ) = 3 - 1 by rfl,
        compBit_full (by omega) (by omega)]
    | m + 4, hn =>
      unfold compactComparatorBody
      set fwd := compLadderCompact hn reg K d hd (r := m) (by omega) ancs hdisj hda
      rw [Circuit.eval_append, Circuit.eval_append,
        eval_compLadderCompact_ket hn reg K d hd (r := m) (by omega) ancs hdisj hda x hanc,
        eval_andOrToffoli_ket]
      set x' : Fin N → Bool :=
        Function.update x c (x c ^^ decide (K ≤ bitsToNat (x ∘ reg)))
      have hanc' : ∀ j : Fin (m + 1), x' (ancs j) = false := fun j ↦ by
        dsimp [x']; rw [Function.update_of_ne (hca j)]; exact hanc j
      have hcb_upd : ∀ j, compBit reg K j x' = compBit reg K j x :=
        fun j ↦ compBit_update_outside reg K j c hc x _
      have hnot_c : ¬∃ j : Fin (m + 1), ancs j = c := fun ⟨j, hj⟩ ↦ hca j hj
      have hnot_r : ¬∃ j : Fin (m + 1), ancs j = reg ⟨m + 3, by omega⟩ :=
        fun ⟨j, hj⟩ ↦ hdisj ⟨m + 3, by omega⟩ j hj.symm
      have hex_m : ∃ j : Fin (m + 1), ancs j = ancs ⟨m, by omega⟩ := ⟨⟨m, by omega⟩, rfl⟩
      have hch_m : hex_m.choose = ⟨m, by omega⟩ := ancs.injective hex_m.choose_spec
      have heq_mid :
          (Function.update
            (fun w ↦ if h : ∃ j : Fin (m + 1), ancs j = w then
              compBit reg K (h.choose.1 + 2) x else x w)
            c
            ((if h : ∃ j : Fin (m + 1), ancs j = c then
                compBit reg K (h.choose.1 + 2) x else x c) ^^
              if Nat.testBit K (m + 3) then
                (if h : ∃ j : Fin (m + 1), ancs j = reg ⟨m + 3, by omega⟩ then
                  compBit reg K (h.choose.1 + 2) x else x (reg ⟨m + 3, by omega⟩)) &&
                (if h : ∃ j : Fin (m + 1), ancs j = ancs ⟨m, by omega⟩ then
                  compBit reg K (h.choose.1 + 2) x else x (ancs ⟨m, by omega⟩))
              else
                (if h : ∃ j : Fin (m + 1), ancs j = reg ⟨m + 3, by omega⟩ then
                  compBit reg K (h.choose.1 + 2) x else x (reg ⟨m + 3, by omega⟩)) ||
                (if h : ∃ j : Fin (m + 1), ancs j = ancs ⟨m, by omega⟩ then
                  compBit reg K (h.choose.1 + 2) x else x (ancs ⟨m, by omega⟩)))) =
          (fun w ↦ if h : ∃ j : Fin (m + 1), ancs j = w then
            compBit reg K (h.choose.1 + 2) x' else x' w) := by
        funext w
        by_cases hwc : w = c
        · subst hwc
          rw [Function.update_self, dite_eq_right hnot_c, dite_eq_right hnot_c,
            dite_eq_right hnot_r, dite_eq_left hex_m, hch_m]
          have hstep :
              (if Nat.testBit K (m + 3) then
                x (reg ⟨m + 3, by omega⟩) && compBit reg K (m + 2) x
              else
                x (reg ⟨m + 3, by omega⟩) || compBit reg K (m + 2) x) =
              decide (K ≤ bitsToNat (x ∘ reg)) := by
            rw [← compBit_succ (j := m + 2) (by omega), show m + 2 + 1 = (m + 4) - 1 by omega,
              compBit_full (by omega) (Nat.lt_of_not_ge hbig)]
          rw [hstep]; simp [x']
        · rw [Function.update_of_ne hwc]
          by_cases hex : ∃ j : Fin (m + 1), ancs j = w
          · rw [dite_eq_left hex, dite_eq_left hex, hcb_upd]
          · rw [dite_eq_right hex, dite_eq_right hex]; dsimp [x']; rw [Function.update_of_ne hwc]
      have hstep := eval_compLadderCompact_ket hn reg K d hd (r := m) (by omega)
        ancs hdisj hda x' hanc'
      exact (congrArg (fun f ↦ (adjointCircuit fwd).eval (ket f)) heq_mid).trans
        ((congrArg (adjointCircuit fwd).eval hstep.symm).trans
          (eval_adjointCircuit_eval fwd (ket x')))

end Papers.arxiv_2411_01131
