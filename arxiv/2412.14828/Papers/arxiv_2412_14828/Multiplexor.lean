module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.TwoQubitDecomp
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplexor Synthesis (`main.tex:199-255, 860-878`)

Proves Lemma 1 (recursive synthesis of `multiplexorRy` and `multiplexorRz` using at most `2^s`
`CNOT` or `CZ` gates, including the `CZ`-peeling optimization of `main.tex:868-870`) and the
conversion of `CNOT`/`CZ` circuits to `SQiSW` circuits, unconditionally under standard Lean axioms.

## Main definitions

- `lastCtrlMultiplexor`: 1-control multiplexor on `m + 1` qubits with control wire `Fin.last m`
  and target wires `0, …, m - 1` (`U₀` on `|0⟩`, `U₁` on `|1⟩`).

## Main results

- `lemma_1_multiplexorRy_cz_left`: `multiplexorRy θ` (`s ≥ 1` controls) equals `CZ_{0,s} * C`
  with `czCount C ≤ 2^s - 1`.
- `lemma_1_multiplexorRy_cnot_bound`, `lemma_1_multiplexorRz_cnot_bound`: `≤ 2^s` `CNOT` gates.
- `lemma_1_multiplexorRy_sqisw_peel`: `multiplexorRy θ` (`s ≥ 1`) equals `CZ_{0,s} * U` where `U`
  uses `≤ 2^(s+1) - 2` `SQiSW` gates.
- `lemma_1_multiplexorRz_sqisw_bound`: `multiplexorRz θ` uses `≤ 2^(s+1)` `SQiSW` gates.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

/-! ### Helper lemmas for `Circuit.mapWires`, `lastCtrlMultiplexor`, and diagonal commutation -/

private lemma circuit_matrix_mapWires_eq_place {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    Circuit.matrix (C.mapWires e) = place e (Circuit.matrix C) := by
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, place_apply]
  have hiff : AgreeOff e y x ↔ (∀ j, (¬∃ i, e i = j) → y j = x j) := by
    constructor
    · intro h j hj; exact h j fun i hi => hj ⟨i, hi⟩
    · intro h j hj; exact h j fun ⟨i, hi⟩ => hj i hi
  rw [if_congr hiff rfl rfl]

private lemma mapWires_isSingleOrCZ {m n : ℕ} (e : Fin m ↪ Fin n) {C : Circuit m}
    (hC : IsSingleOrCZ C) : IsSingleOrCZ (C.mapWires e) := by
  rw [isSingleOrCZ_iff] at hC ⊢
  intro g hg
  induction C with
  | nil => simp [Circuit.mapWires_nil] at hg
  | cons a rest ih =>
    rw [Circuit.mapWires_cons, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · exact hC a List.mem_cons_self
    · exact ih (fun x hx => hC x (List.mem_cons_of_mem a hx)) hmem

private lemma mapWires_czCount {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    czCount (C.mapWires e) = czCount C := by
  induction C with
  | nil => simp [Circuit.mapWires_nil]
  | cons a rest ih =>
    rw [Circuit.mapWires_cons, czCount_cons, czCount_cons, ih]
    rfl

private lemma mapWires_isSingleOrCNOT {m n : ℕ} (e : Fin m ↪ Fin n) {C : Circuit m}
    (hC : IsSingleOrCNOT C) : IsSingleOrCNOT (C.mapWires e) := by
  rw [isSingleOrCNOT_iff] at hC ⊢
  intro g hg
  induction C with
  | nil => simp [Circuit.mapWires_nil] at hg
  | cons a rest ih =>
    rw [Circuit.mapWires_cons, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · exact hC a List.mem_cons_self
    · exact ih (fun x hx => hC x (List.mem_cons_of_mem a hx)) hmem

private lemma mapWires_cnotCount {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    cnotCount (C.mapWires e) = cnotCount C := by
  induction C with
  | nil => simp [Circuit.mapWires_nil]
  | cons a rest ih =>
    rw [Circuit.mapWires_cons, cnotCount_cons, cnotCount_cons, ih]
    rfl

private lemma place_comp_emb {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n) (G : Gate k) :
    place e₂ (place e₁ G) = place (e₁.trans e₂) G := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply, place_apply]
  by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin m, e₂ i = j) → y j = x j
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ j : Fin m, (¬∃ i : Fin k, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j
    · rw [ite_eq_left h2]
      have h3 : ∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
        intro j hj
        by_cases hm : ∃ l : Fin m, e₂ l = j
        · rcases hm with ⟨l, rfl⟩
          exact h2 l fun ⟨i, hi⟩ => hj ⟨i, by simp [Function.Embedding.trans_apply, hi]⟩
        · exact h1 j hm
      rw [ite_eq_left h3]
      rfl
    · rw [ite_eq_right h2]
      have h3 : ¬∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
        intro hall
        apply h2
        intro l hl
        exact hall (e₂ l) fun ⟨i, hi⟩ => hl ⟨i, e₂.injective hi⟩
      rw [ite_eq_right h3]
  · rw [ite_eq_right h1]
    have h3 : ¬∀ j : Fin n, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
      intro hall
      apply h1
      intro j hj
      exact hall j fun ⟨i, hi⟩ => hj ⟨e₁ i, hi⟩
    rw [ite_eq_right h3]

private lemma star_cz : star cz = cz := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [gate2EquivUnitaryFin4_star, gate2EquivUnitaryFin4_cz]
  ext i j; fin_cases i <;> fin_cases j <;> simp [czMatrix_apply, star_apply]

private lemma cz_mul_self : cz * cz = 1 := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one, gate2EquivUnitaryFin4_cz]
  ext i j; fin_cases i <;> fin_cases j <;> simp [czMatrix_apply, Matrix.mul_apply]

private lemma star_cnot : star Gate.cnot = Gate.cnot := by
  apply Subtype.ext
  ext y x
  change star ((Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) x y) =
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x
  rw [Gate.cnot_apply, Gate.cnot_apply]
  have hiff : x = Function.update y 1 (y 1 ^^ y 0) ↔ y = Function.update x 1 (x 1 ^^ x 0) := by
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> simp
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

private lemma cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  have h : Gate.cnot * star Gate.cnot = 1 := Subtype.ext (mem_unitaryGroup_iff.mp Gate.cnot.2)
  rwa [star_cnot] at h

private lemma star_circuit_cz {n : ℕ} {C : Circuit n} (hC : IsSingleOrCZ C) :
    ∃ D : Circuit n, IsSingleOrCZ D ∧ czCount D = czCount C ∧
      Circuit.matrix D = star (Circuit.matrix C) := by
  induction C with
  | nil =>
    exact ⟨[], by simp [isSingleOrCZ_iff], by simp, by simp [Circuit.matrix_nil]⟩
  | cons g rest ih =>
    rw [isSingleOrCZ_iff] at hC
    have hrest : IsSingleOrCZ rest := by
      rw [isSingleOrCZ_iff]; exact fun x hx => hC x (List.mem_cons_of_mem g hx)
    obtain ⟨D, hD, hcnt, hmat⟩ := ih hrest
    rw [Circuit.matrix_cons, star_mul, czCount_cons]
    rcases hC g List.mem_cons_self with h1 | ⟨h2, hcz⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1; subst h1
      refine ⟨D ++ [⟨1, star G, e⟩], ?_, ?_, ?_⟩
      · rw [isSingleOrCZ_iff] at hD ⊢
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD x hx
        · exact Or.inl rfl
      · simp [hcnt]
      · simp [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
          hmat, place_star]
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hcz; subst h2; dsimp only at hcz; subst hcz
      refine ⟨D ++ [⟨2, cz, e⟩], ?_, ?_, ?_⟩
      · rw [isSingleOrCZ_iff] at hD ⊢
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD x hx
        · exact Or.inr ⟨rfl, rfl⟩
      · simp [hcnt, Nat.add_comm]
      · simp [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
          hmat, place_star, star_cz]

private lemma star_circuit_cnot {n : ℕ} {C : Circuit n} (hC : IsSingleOrCNOT C) :
    ∃ D : Circuit n, IsSingleOrCNOT D ∧ cnotCount D = cnotCount C ∧
      Circuit.matrix D = star (Circuit.matrix C) := by
  induction C with
  | nil =>
    exact ⟨[], by simp [isSingleOrCNOT_iff], by simp, by simp [Circuit.matrix_nil]⟩
  | cons g rest ih =>
    rw [isSingleOrCNOT_iff] at hC
    have hrest : IsSingleOrCNOT rest := by
      rw [isSingleOrCNOT_iff]; exact fun x hx => hC x (List.mem_cons_of_mem g hx)
    obtain ⟨D, hD, hcnt, hmat⟩ := ih hrest
    rw [Circuit.matrix_cons, star_mul, cnotCount_cons]
    rcases hC g List.mem_cons_self with h1 | ⟨h2, hcn⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1; subst h1
      refine ⟨D ++ [⟨1, star G, e⟩], ?_, ?_, ?_⟩
      · rw [isSingleOrCNOT_iff] at hD ⊢
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD x hx
        · exact Or.inl rfl
      · simp [hcnt]
      · simp [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
          hmat, place_star]
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hcn; subst h2; dsimp only at hcn; subst hcn
      refine ⟨D ++ [⟨2, Gate.cnot, e⟩], ?_, ?_, ?_⟩
      · rw [isSingleOrCNOT_iff] at hD ⊢
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD x hx
        · exact Or.inr ⟨rfl, rfl⟩
      · simp [hcnt, Nat.add_comm]
      · simp [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
          hmat, place_star, star_cnot]

private lemma star_multiplexorRy {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    star (multiplexorRy θ) = multiplexorRy (fun c => -(θ c)) := by
  have hgateRy_entry (r : ℝ) (a b : Fin 1 → Bool) :
      (gateRy r : Matrix _ _ ℂ) a b = matRy r (bit1EquivFin2 a) (bit1EquivFin2 b) := by
    rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRy]
  apply Subtype.ext
  ext y x
  change star ((multiplexorRy θ : Matrix _ _ ℂ) x y) = _
  rw [multiplexorRy_eq, multiplexorRy_eq, multiplexor_apply, multiplexor_apply]
  have hiff : (bitSplitEquiv s 1 x).1 = (bitSplitEquiv s 1 y).1 ↔
      (bitSplitEquiv s 1 y).1 = (bitSplitEquiv s 1 x).1 := eq_comm
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rw [← h, hgateRy_entry, hgateRy_entry]
    have hconj_cos (r : ℝ) :
        (starRingEnd ℂ) (Complex.cos ((r : ℂ) / 2)) = Complex.cos ((r : ℂ) / 2) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, Complex.conj_ofReal]
    have hconj_sin (r : ℝ) :
        (starRingEnd ℂ) (Complex.sin ((r : ℂ) / 2)) = Complex.sin ((r : ℂ) / 2) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin, Complex.conj_ofReal]
    generalize bit1EquivFin2 (bitSplitEquiv s 1 y).2 = a
    generalize bit1EquivFin2 (bitSplitEquiv s 1 x).2 = b
    fin_cases a <;> fin_cases b <;> simp [matRy_apply, neg_div, hconj_cos, hconj_sin]
  · simp

private lemma star_multiplexorRz {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    star (multiplexorRz θ) = multiplexorRz (fun c => -(θ c)) := by
  have hgateRz_entry (r : ℝ) (a b : Fin 1 → Bool) :
      (gateRz r : Matrix _ _ ℂ) a b = matRz r (bit1EquivFin2 a) (bit1EquivFin2 b) := by
    rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRz]
  apply Subtype.ext
  ext y x
  change star ((multiplexorRz θ : Matrix _ _ ℂ) x y) = _
  rw [multiplexorRz_eq, multiplexorRz_eq, multiplexor_apply, multiplexor_apply]
  have hiff : (bitSplitEquiv s 1 x).1 = (bitSplitEquiv s 1 y).1 ↔
      (bitSplitEquiv s 1 y).1 = (bitSplitEquiv s 1 x).1 := eq_comm
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rw [← h, hgateRz_entry, hgateRz_entry]
    generalize bit1EquivFin2 (bitSplitEquiv s 1 y).2 = a
    generalize bit1EquivFin2 (bitSplitEquiv s 1 x).2 = b
    fin_cases a <;> fin_cases b <;>
      simp [matRz_apply, neg_div, ← Complex.exp_conj, map_ofNat]
  · simp

/-- 1-control multiplexor on `m + 1` qubits with control wire `Fin.last m` and target wires
`0, …, m - 1`, applying `U₀` when bit `Fin.last m` is `false` and `U₁` when it is `true`. -/
noncomputable def lastCtrlMultiplexor {m : ℕ} (U₀ U₁ : Gate m) : Gate (m + 1) :=
  ⟨Matrix.of fun y x =>
      if y (Fin.last m) = x (Fin.last m) then
        ((if x (Fin.last m) then U₁ else U₀) : Matrix _ _ ℂ) (Fin.init y) (Fin.init x)
      else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eSnoc : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun v => (Fin.init v, v (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => Prod.ext (by simp) (by simp) }
    rw [Fintype.sum_equiv eSnoc _ (fun p =>
      (if y (Fin.last m) = p.2 then
        ((if p.2 then U₁ else U₀) : Matrix _ _ ℂ) (Fin.init y) p.1 else 0) *
      star (if x (Fin.last m) = p.2 then
        ((if p.2 then U₁ else U₀) : Matrix _ _ ℂ) (Fin.init x) p.1 else 0)) (fun v => by
      simp [eSnoc, star_apply])]
    rw [Fintype.sum_prod_type]
    have hEq : (y = x) ↔ y (Fin.last m) = x (Fin.last m) ∧ Fin.init y = Fin.init x := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hl, hi⟩
        rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hl, hi]
    rw [if_congr hEq rfl rfl]
    by_cases hb : y (Fin.last m) = x (Fin.last m)
    · rw [Finset.sum_comm, Finset.sum_eq_single (x (Fin.last m))]
      · simp only [hb, ↓reduceIte, true_and]
        have hU := congrFun (congrFun (mem_unitaryGroup_iff.mp
          (if x (Fin.last m) then U₁ else U₀).2) (Fin.init y)) (Fin.init x)
        cases hx : x (Fin.last m) <;>
          simpa [hx, Matrix.mul_apply, star_apply, Matrix.one_apply] using hU
      · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hb, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right fun h => hb h.1]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hyb : y (Fin.last m) = b
      · have hxb : x (Fin.last m) ≠ b := fun h => hb (hyb.trans h.symm)
        simp [hyb, hxb]
      · simp [hyb]⟩

theorem lastCtrlMultiplexor_apply {m : ℕ} (U₀ U₁ : Gate m) (y x : Fin (m + 1) → Bool) :
    (lastCtrlMultiplexor U₀ U₁ : Matrix _ _ ℂ) y x =
      if y (Fin.last m) = x (Fin.last m) then
        ((if x (Fin.last m) then U₁ else U₀) : Matrix _ _ ℂ) (Fin.init y) (Fin.init x)
      else 0 := by rfl

theorem lastCtrlMultiplexor_mul {m : ℕ} (U₀ U₁ V₀ V₁ : Gate m) :
    lastCtrlMultiplexor U₀ U₁ * lastCtrlMultiplexor V₀ V₁ =
      lastCtrlMultiplexor (U₀ * V₀) (U₁ * V₁) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, lastCtrlMultiplexor_apply]
  let eSnoc : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun v => (Fin.init v, v (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun v => Fin.snoc_init_self v
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  rw [Fintype.sum_equiv eSnoc _ (fun p =>
    (if y (Fin.last m) = p.2 then
      ((if p.2 then U₁ else U₀) : Matrix _ _ ℂ) (Fin.init y) p.1 else 0) *
    (if p.2 = x (Fin.last m) then
      ((if x (Fin.last m) then V₁ else V₀) : Matrix _ _ ℂ) p.1 (Fin.init x) else 0)) (fun v => by
    simp [eSnoc, lastCtrlMultiplexor_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  by_cases hb : y (Fin.last m) = x (Fin.last m)
  · rw [ite_eq_left hb, Finset.sum_eq_single (x (Fin.last m))]
    · cases hx : x (Fin.last m) <;> simp [hb, hx, Submonoid.coe_mul, Matrix.mul_apply]
    · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases hxb : b = x (Fin.last m)
    · have hyb : y (Fin.last m) ≠ b := fun h => hb (h.trans hxb)
      simp [hyb]
    · simp [hxb]

theorem place_castSuccEmb_eq_lastCtrlMultiplexor {m : ℕ} (G : Gate m) :
    place Fin.castSuccEmb G = lastCtrlMultiplexor G G := by
  apply Subtype.ext
  ext y x
  rw [place_apply, lastCtrlMultiplexor_apply]
  have hiff : (∀ j : Fin (m + 1), (¬∃ i : Fin m, Fin.castSuccEmb i = j) → y j = x j) ↔
      y (Fin.last m) = x (Fin.last m) := by
    constructor
    · intro h
      exact h (Fin.last m) fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
    · intro h j hj
      revert hj
      refine Fin.lastCases (fun _ => h) (fun i hj => ?_) j
      exact absurd ⟨i, Fin.castSuccEmb_apply i⟩ hj
  rw [if_congr hiff rfl rfl]
  split_ifs <;> rfl

/-- Placing `cz` on `(q, Fin.last m)` is a 1-control multiplexor on `Fin.last m`. -/
theorem place_cz_last_eq_lastCtrlMultiplexor {m : ℕ} (q : Fin m) :
    place (wire2 q.castSucc (Fin.last m) (Fin.castSucc_ne_last q)) cz =
      lastCtrlMultiplexor 1 (place (wire1 q) gateZ) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, lastCtrlMultiplexor_apply]
  let e := wire2 q.castSucc (Fin.last m) (Fin.castSucc_ne_last q)
  have he0 : e 0 = q.castSucc := wire2_zero _ _ _
  have he1 : e 1 = Fin.last m := wire2_one _ _ _
  by_cases hlast : y (Fin.last m) = x (Fin.last m)
  · rw [ite_eq_left hlast]
    by_cases hrest : ∀ j : Fin (m + 1), (¬∃ i : Fin 2, e i = j) → y j = x j
    · rw [ite_eq_left hrest]
      rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_cz, czMatrix_apply]
      have hq_iff : Fin.init y = Fin.init x ↔ y q.castSucc = x q.castSucc := by
        constructor
        · intro h; exact congrFun h q
        · intro hq
          funext j
          by_cases hj : j = q
          · subst hj; exact hq
          · exact hrest j.castSucc fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hj (Fin.castSucc_injective m (by rw [← he0]; exact hi.symm))
              · exact Fin.castSucc_ne_last j (by rw [← he1]; exact hi.symm)
      cases hx : x (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply, hq_iff]
        have hy : y (Fin.last m) = false := hlast.trans hx
        cases hyq : y q.castSucc <;> cases hxq : x q.castSucc <;>
          simp [bit2EquivFin4_apply, Function.comp_apply, hy, hx, hyq, hxq]
      · simp only [↓reduceIte, place_apply]
        have hrest1 : ∀ j : Fin m, (¬∃ i : Fin 1, wire1 q i = j) → Fin.init y j = Fin.init x j := by
          intro j hj
          exact hrest j.castSucc fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hj ⟨0, by
                rw [wire1_apply]
                exact Fin.castSucc_injective m (by
                  change e 0 = j.castSucc at hi; rw [he0] at hi; exact hi)⟩
            · exact Fin.castSucc_ne_last j (by rw [← he1]; exact hi.symm)
        rw [ite_eq_left hrest1, gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateZ, matZ_apply]
        have hy : y (Fin.last m) = true := hlast.trans hx
        cases hyq : y q.castSucc <;> cases hxq : x q.castSucc <;>
          simp [bit2EquivFin4_apply, bit1EquivFin2_apply, Function.comp_apply,
            wire1_apply, Fin.init, hy, hx, hyq, hxq]
    · rw [ite_eq_right hrest]
      have hne_init : Fin.init y ≠ Fin.init x := by
        intro heq
        apply hrest
        intro j hj
        refine Fin.lastCases hlast (fun i => ?_) j
        exact congrFun heq i
      cases hx : x (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply, hne_init,
          ↓reduceIte]
      · simp only [↓reduceIte, place_apply]
        have hnot1 : ¬∀ j : Fin m, (¬∃ i : Fin 1, wire1 q i = j) → Fin.init y j = Fin.init x j := by
          intro hall
          apply hrest
          intro j hj
          revert hj
          refine Fin.lastCases (fun _ => hlast) (fun i hj => ?_) j
          exact hall i fun ⟨k, hk⟩ => hj ⟨0, by
            rw [he0]; rw [wire1_apply] at hk; exact congrArg Fin.castSucc hk⟩
        rw [ite_eq_right hnot1]
  · rw [ite_eq_right hlast]
    by_cases hrest : ∀ j : Fin (m + 1), (¬∃ i : Fin 2, e i = j) → y j = x j
    · rw [ite_eq_left hrest, gate2_apply_eq_fin4, gate2EquivUnitaryFin4_cz, czMatrix_apply]
      have hne : bit2EquivFin4 (y ∘ e) ≠ bit2EquivFin4 (x ∘ e) := by
        intro h
        have h1 := congrFun (bit2EquivFin4.injective h) 1
        simp only [Function.comp_apply, he1] at h1
        exact hlast h1
      rw [ite_eq_right hne]
    · rw [ite_eq_right hrest]

/-- Any diagonal gate `D` on the control qubits `0, …, m - 1` commutes with any multiplexor
`multiplexor U : Gate (m + 1)` controlled by `0, …, m - 1` (`main.tex:905`). -/
theorem place_castSuccEmb_diag_comm_multiplexor {m : ℕ} {D : Gate m} (hD : IsDiagonalGate D)
    (U : (Fin m → Bool) → Gate 1) :
    place Fin.castSuccEmb D * multiplexor U = multiplexor U * place Fin.castSuccEmb D := by
  have hcast_apply (G : Gate m) (y x : Fin (m + 1) → Bool) :
      (place Fin.castSuccEmb G : Matrix _ _ ℂ) y x =
        if y (Fin.last m) = x (Fin.last m) then (G : Matrix _ _ ℂ) (Fin.init y) (Fin.init x)
        else 0 := by
    rw [place_castSuccEmb_eq_lastCtrlMultiplexor, lastCtrlMultiplexor_apply]
    split_ifs <;> rfl
  have hsplit1 (z : Fin (m + 1) → Bool) : (bitSplitEquiv m 1 z).1 = Fin.init z := by
    funext i; rw [bitSplitEquiv_apply]; rfl
  have hdiag_entry (y x : Fin (m + 1) → Bool) :
      (place Fin.castSuccEmb D : Matrix _ _ ℂ) y x =
        if y = x then (D : Matrix _ _ ℂ) (Fin.init y) (Fin.init y) else 0 := by
    rw [hcast_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      split_ifs with hlast
      · have hne : Fin.init y ≠ Fin.init x := by
          intro h; apply hyx
          rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, h, hlast]
        exact (isDiagonalGate_iff D).mp hD _ _ hne
      · rfl
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [hdiag_entry, ↓reduceIte, multiplexor_apply, hsplit1]
    by_cases hc : Fin.init y = Fin.init x
    · rw [ite_eq_left hc, hc]; ring
    · rw [ite_eq_right hc]; ring
  · intro z _ hz; simp [hdiag_entry, hz]
  · intro hm; exact absurd (Finset.mem_univ x) hm
  · intro z _ hz; simp [hdiag_entry, Ne.symm hz]
  · intro hm; exact absurd (Finset.mem_univ y) hm

/-! ### Lemma 1: Recursive synthesis of `multiplexorRy` and `multiplexorRz` (`main.tex:199-255`) -/

/-- One-step `CZ`-based recursive decomposition of `multiplexorRy` (`main.tex:199-255`). -/
theorem multiplexorRy_step_cz {s : ℕ} (θ : (Fin (s + 1) → Bool) → ℝ) :
    let α : (Fin s → Bool) → ℝ := fun c => (θ (Fin.cons false c) + θ (Fin.cons true c)) / 2
    let β : (Fin s → Bool) → ℝ := fun c => (θ (Fin.cons false c) - θ (Fin.cons true c)) / 2
    let cz0 := place (wire2 (0 : Fin (s + 2)) (Fin.last (s + 1)) (by simp [Fin.ext_iff])) cz
    multiplexorRy θ =
      cz0 * place (Fin.succEmb (s + 1)) (multiplexorRy β) * cz0 *
        place (Fin.succEmb (s + 1)) (multiplexorRy α) := by
  intro α β cz0
  have hcz0_apply (y x : Fin (s + 2) → Bool) :
      (cz0 : Matrix _ _ ℂ) y x =
        if y = x then (if y 0 && y (Fin.last (s + 1)) then -1 else 1) else 0 := by
    dsimp only [cz0]
    rw [place_apply]
    let e := wire2 (0 : Fin (s + 2)) (Fin.last (s + 1)) (by simp [Fin.ext_iff])
    have he0 : e 0 = 0 := wire2_zero _ _ _
    have he1 : e 1 = Fin.last (s + 1) := wire2_one _ _ _
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, gate2_apply_eq_fin4,
        gate2EquivUnitaryFin4_cz, czMatrix_apply]
      cases h0 : y 0 <;> cases hl : y (Fin.last (s + 1)) <;>
        simp [bit2EquivFin4_apply, Function.comp_apply, h0, hl]
    · rw [ite_eq_right hyx]
      split_ifs with hrest
      · rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_cz, czMatrix_apply]
        have hne : bit2EquivFin4 (y ∘ e) ≠ bit2EquivFin4 (x ∘ e) := by
          intro h
          have heq := bit2EquivFin4.injective h
          apply hyx
          funext j
          by_cases hj0 : j = 0
          · subst hj0; simpa [he0] using congrFun heq 0
          · by_cases hjl : j = Fin.last (s + 1)
            · subst hjl; simpa [he1] using congrFun heq 1
            · exact hrest j fun ⟨i, hi⟩ => by
                fin_cases i
                · exact hj0 (by rw [← he0]; exact hi.symm)
                · exact hjl (by rw [← he1]; exact hi.symm)
        rw [ite_eq_right hne]
      · rfl
  have hry_entry (r : ℝ) (a b : Bool) :
      (gateRy r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
        matRy r (if a then 1 else 0) (if b then 1 else 0) := by
    rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRy, bit1EquivFin2_apply,
      bit1EquivFin2_apply]
  have hsucc_mux (γ : (Fin s → Bool) → ℝ) (y x : Fin (s + 2) → Bool) :
      (place (Fin.succEmb (s + 1)) (multiplexorRy γ) : Matrix _ _ ℂ) y x =
        if (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1 then
          (gateRy (γ (fun i : Fin s => x i.succ.castSucc)) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last (s + 1))) (fun _ => x (Fin.last (s + 1)))
        else 0 := by
    rw [place_apply, multiplexorRy_eq, multiplexor_apply]
    have hiff : ((∀ j : Fin (s + 2), (¬∃ i : Fin (s + 1), Fin.succEmb (s + 1) i = j) → y j = x j) ∧
        (bitSplitEquiv s 1 (y ∘ Fin.succEmb (s + 1))).1 =
          (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).1) ↔
        (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1 := by
      simp only [bitSplitEquiv_apply, funext_iff, Function.comp_apply, Fin.coe_succEmb]
      constructor
      · rintro ⟨h0, hs⟩ k
        refine Fin.cases ?_ (fun i => ?_) k
        · exact h0 0 fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
        · exact hs i
      · intro hall
        refine ⟨fun j hj => ?_, fun i => hall i.succ⟩
        revert hj
        refine Fin.cases (fun _ => hall 0) (fun i hj => absurd ⟨i, rfl⟩ hj) j
    by_cases hc : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1
    · rw [ite_eq_left hc]
      have ⟨h0, hs⟩ := hiff.mpr hc
      rw [ite_eq_left h0, ite_eq_left hs]
      have harg : (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).1 =
          fun i : Fin s => x i.succ.castSucc := by
        funext i; rw [bitSplitEquiv_apply]; rfl
      have hy2 : (bitSplitEquiv s 1 (y ∘ Fin.succEmb (s + 1))).2 =
          fun _ => y (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg y (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      have hx2 : (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).2 =
          fun _ => x (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      rw [harg, hy2, hx2]
    · rw [ite_eq_right hc]
      split_ifs with h0 hs
      · exact absurd (hiff.mp ⟨h0, hs⟩) hc
      · rfl
      · rfl
  have hmul_ry (a b : ℝ) : matRy a * matRy b = matRy (a + b) := by
    have harg : (a + b) / 2 = a / 2 + b / 2 := by ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [matRy_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, harg, Real.cos_add, Real.sin_add,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
  have hz_ry_z (r : ℝ) : matZ * matRy r * matZ = matRy (-r) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matZ_apply, matRy_apply, Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  apply Subtype.ext
  ext y x
  rw [multiplexorRy_eq, multiplexor_apply]
  have hprod : ((cz0 * place (Fin.succEmb (s + 1)) (multiplexorRy β) * cz0 *
      place (Fin.succEmb (s + 1)) (multiplexorRy α) : Gate (s + 2)) : Matrix _ _ ℂ) y x =
      if (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1 then
        let c : Fin s → Bool := fun i => x i.succ.castSucc
        ((if x 0 then matZ else 1) * matRy (β c) * (if x 0 then matZ else 1) * matRy (α c))
          (if y (Fin.last (s + 1)) then 1 else 0) (if x (Fin.last (s + 1)) then 1 else 0)
      else 0 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul]
    rw [Matrix.mul_apply]
    have hdiag_left (A : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (u v) :
        ((cz0 : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) * A) u v =
          (if u 0 && u (Fin.last (s + 1)) then (-1 : ℂ) else 1) * A u v := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · simp [hcz0_apply]
      · intro z _ hz; simp [hcz0_apply, Ne.symm hz]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    have hdiag_right (A : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (u v) :
        (A * (cz0 : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ)) u v =
          A u v * (if v 0 && v (Fin.last (s + 1)) then (-1 : ℂ) else 1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single v]
      · simp [hcz0_apply]
      · intro z _ hz; simp [hcz0_apply, hz]
      · intro hm; exact absurd (Finset.mem_univ v) hm
    simp only [hdiag_right, hdiag_left, hsucc_mux]
    by_cases hc : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1
    · rw [ite_eq_left hc]
      let zf : Bool → (Fin (s + 2) → Bool) := fun b => Fin.snoc (Fin.init x) b
      have hzf_split (b : Bool) : (bitSplitEquiv (s + 1) 1 (zf b)).1 =
          (bitSplitEquiv (s + 1) 1 x).1 := by
        funext i
        rw [bitSplitEquiv_apply, bitSplitEquiv_apply]
        have hcast : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
        simp [zf, hcast, Fin.init]
      have hzf_last (b : Bool) : zf b (Fin.last (s + 1)) = b := Fin.snoc_last _ _
      have hzf0 (b : Bool) : zf b 0 = x 0 := by
        have h : (0 : Fin (s + 2)) = (0 : Fin (s + 1)).castSucc := rfl
        rw [h]; simp [zf, Fin.init]
      have hy0 : y 0 = x 0 := by
        have := congrFun hc 0
        simp only [bitSplitEquiv_apply] at this
        exact this
      have hsum_eq : ∑ z : Fin (s + 2) → Bool,
          (if y 0 && y (Fin.last (s + 1)) then (-1 : ℂ) else 1) *
            (if (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 z).1 then
              (gateRy (β fun i => z i.succ.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ => y (Fin.last (s + 1))) (fun _ => z (Fin.last (s + 1)))
            else 0) *
            (if z 0 && z (Fin.last (s + 1)) then (-1 : ℂ) else 1) *
            (if (bitSplitEquiv (s + 1) 1 z).1 = (bitSplitEquiv (s + 1) 1 x).1 then
              (gateRy (α fun i => x i.succ.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ => z (Fin.last (s + 1))) (fun _ => x (Fin.last (s + 1)))
            else 0) =
          ∑ b : Bool,
            (if x 0 && y (Fin.last (s + 1)) then (-1 : ℂ) else 1) *
            (gateRy (β fun i => x i.succ.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y (Fin.last (s + 1))) (fun _ => b) *
            (if x 0 && b then (-1 : ℂ) else 1) *
            (gateRy (α fun i => x i.succ.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => b) (fun _ => x (Fin.last (s + 1))) := by
        rw [← Finset.sum_subset (s₁ := {zf false, zf true}) (Finset.subset_univ _)]
        · have hne : zf false ≠ zf true := fun h => by
            have := congrFun h (Fin.last (s + 1)); simp [hzf_last] at this
          rw [Finset.sum_pair hne, Fintype.sum_bool]
          have harg (b : Bool) : (fun i : Fin s => zf b i.succ.castSucc) =
              (fun i : Fin s => x i.succ.castSucc) := by
            funext i; dsimp only [zf]; rw [Fin.snoc_castSucc]; rfl
          simp only [hzf_split, hc, ↓reduceIte, hzf_last, hzf0, hy0, harg]
          ring
        · intro z _ hz
          have hne : (bitSplitEquiv (s + 1) 1 z).1 ≠ (bitSplitEquiv (s + 1) 1 x).1 := by
            intro h
            apply hz
            have hinit : Fin.init z = Fin.init x := by
              funext i
              have hi := congrFun h i
              have hcast : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
              simpa [bitSplitEquiv_apply, Fin.init, hcast] using hi
            cases hzl : z (Fin.last (s + 1))
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              left; rw [← Fin.snoc_init_self z, hinit, hzl]
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              right; rw [← Fin.snoc_init_self z, hinit, hzl]
          simp [hne]
      rw [hsum_eq, Fintype.sum_bool]
      simp only [hry_entry]
      cases hx0 : x 0 <;> cases hyl : y (Fin.last (s + 1)) <;> cases hxl : x (Fin.last (s + 1)) <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, matZ_apply] <;> ring
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 z).1
      · have h2 : (bitSplitEquiv (s + 1) 1 z).1 ≠ (bitSplitEquiv (s + 1) 1 x).1 :=
          fun h2 => hc (h1.trans h2)
        simp [h2]
      · simp [h1]
  rw [hprod]
  by_cases hc : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hcons : (bitSplitEquiv (s + 1) 1 x).1 =
        Fin.cons (x 0) (fun i : Fin s => x i.succ.castSucc) := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [bitSplitEquiv_apply]; exact congrArg x (Fin.ext rfl)
      · rw [bitSplitEquiv_apply]; exact congrArg x (Fin.ext rfl)
    have hylast : (bitSplitEquiv (s + 1) 1 y).2 = fun _ => y (Fin.last (s + 1)) := by
      funext j; fin_cases j; rw [bitSplitEquiv_apply]
      exact congrArg y (Fin.ext (by simp [Fin.natAdd, Fin.last]))
    have hxlast : (bitSplitEquiv (s + 1) 1 x).2 = fun _ => x (Fin.last (s + 1)) := by
      funext j; fin_cases j; rw [bitSplitEquiv_apply]
      exact congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.last]))
    rw [hcons, hylast, hxlast, hry_entry]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, hmul_ry]
      congr 2; dsimp only [α, β]; ring
    · simp only [↓reduceIte, hz_ry_z, hmul_ry]
      congr 2; dsimp only [α, β]; ring
  · rw [ite_eq_right hc, ite_eq_right hc]

private lemma multiplexorRz_step_cnot {s : ℕ} (θ : (Fin (s + 1) → Bool) → ℝ) :
    let α : (Fin s → Bool) → ℝ := fun c => (θ (Fin.cons false c) + θ (Fin.cons true c)) / 2
    let β : (Fin s → Bool) → ℝ := fun c => (θ (Fin.cons false c) - θ (Fin.cons true c)) / 2
    let cn0 := place (wire2 (0 : Fin (s + 2)) (Fin.last (s + 1)) (by simp [Fin.ext_iff])) Gate.cnot
    multiplexorRz θ =
      cn0 * place (Fin.succEmb (s + 1)) (multiplexorRz β) * cn0 *
        place (Fin.succEmb (s + 1)) (multiplexorRz α) := by
  intro α β cn0
  have hcn0_apply (y x : Fin (s + 2) → Bool) :
      (cn0 : Matrix _ _ ℂ) y x =
        if y = Function.update x (Fin.last (s + 1)) (xor (x (Fin.last (s + 1))) (x 0)) then 1
        else 0 := by
    dsimp only [cn0]
    rw [place_apply]
    let e := wire2 (0 : Fin (s + 2)) (Fin.last (s + 1)) (by simp [Fin.ext_iff])
    have he0 : e 0 = 0 := wire2_zero _ _ _
    have he1 : e 1 = Fin.last (s + 1) := wire2_one _ _ _
    by_cases hy : y = Function.update x (Fin.last (s + 1)) (xor (x (Fin.last (s + 1))) (x 0))
    · subst hy
      rw [ite_eq_left rfl]
      have hrest : ∀ j : Fin (s + 2), (¬∃ i : Fin 2, e i = j) →
          Function.update x (Fin.last (s + 1)) (xor (x (Fin.last (s + 1))) (x 0)) j = x j := by
        intro j hj
        have hjl : j ≠ Fin.last (s + 1) := fun h => hj ⟨1, he1.trans h.symm⟩
        exact Function.update_of_ne hjl _ _
      rw [ite_eq_left hrest, Gate.cnot_apply]
      have hupd : (Function.update x (Fin.last (s + 1)) (xor (x (Fin.last (s + 1))) (x 0))) ∘ e =
          Function.update (x ∘ e) 1 (xor ((x ∘ e) 1) ((x ∘ e) 0)) := by
        funext i; fin_cases i
        · simp [Function.comp_apply, he0]
        · simp [Function.comp_apply, he0, he1]
      change (if (Function.update x (Fin.last (s + 1)) (x (Fin.last (s + 1)) ^^ x 0)) ∘ e =
          Function.update (x ∘ e) 1 ((x ∘ e) 1 ^^ (x ∘ e) 0) then (1 : ℂ) else 0) = 1
      rw [ite_eq_left hupd]
    · rw [ite_eq_right hy]
      split_ifs with hrest
      · rw [Gate.cnot_apply]
        have hne : y ∘ e ≠ Function.update (x ∘ e) 1 (xor ((x ∘ e) 1) ((x ∘ e) 0)) := by
          intro h
          apply hy
          funext j
          by_cases hjl : j = Fin.last (s + 1)
          · subst hjl
            have := congrFun h 1
            simpa [Function.comp_apply, he0, he1] using this
          · rw [Function.update_of_ne hjl]
            by_cases hj0 : j = 0
            · subst hj0
              have := congrFun h 0
              simpa [Function.comp_apply, he0] using this
            · exact hrest j fun ⟨i, hi⟩ => by
                fin_cases i
                · exact hj0 (by rw [← he0]; exact hi.symm)
                · exact hjl (by rw [← he1]; exact hi.symm)
        change (if y ∘ e = Function.update (x ∘ e) 1 ((x ∘ e) 1 ^^ (x ∘ e) 0) then (1 : ℂ) else 0)
            = 0
        rw [ite_eq_right hne]
      · rfl
  have hrz_entry (r : ℝ) (a b : Bool) :
      (gateRz r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
        matRz r (if a then 1 else 0) (if b then 1 else 0) := by
    rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRz, bit1EquivFin2_apply,
      bit1EquivFin2_apply]
  have hsucc_mux (γ : (Fin s → Bool) → ℝ) (y x : Fin (s + 2) → Bool) :
      (place (Fin.succEmb (s + 1)) (multiplexorRz γ) : Matrix _ _ ℂ) y x =
        if (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1 then
          (gateRz (γ (fun i : Fin s => x i.succ.castSucc)) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last (s + 1))) (fun _ => x (Fin.last (s + 1)))
        else 0 := by
    rw [place_apply, multiplexorRz_eq, multiplexor_apply]
    have hiff : ((∀ j : Fin (s + 2), (¬∃ i : Fin (s + 1), Fin.succEmb (s + 1) i = j) → y j = x j) ∧
        (bitSplitEquiv s 1 (y ∘ Fin.succEmb (s + 1))).1 =
          (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).1) ↔
        (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1 := by
      simp only [bitSplitEquiv_apply, funext_iff, Function.comp_apply, Fin.coe_succEmb]
      constructor
      · rintro ⟨h0, hs⟩ k
        refine Fin.cases ?_ (fun i => ?_) k
        · exact h0 0 fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
        · exact hs i
      · intro hall
        refine ⟨fun j hj => ?_, fun i => hall i.succ⟩
        revert hj
        refine Fin.cases (fun _ => hall 0) (fun i hj => absurd ⟨i, rfl⟩ hj) j
    by_cases hc : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1
    · rw [ite_eq_left hc]
      have ⟨h0, hs⟩ := hiff.mpr hc
      rw [ite_eq_left h0, ite_eq_left hs]
      have harg : (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).1 =
          fun i : Fin s => x i.succ.castSucc := by
        funext i; rw [bitSplitEquiv_apply]; rfl
      have hy2 : (bitSplitEquiv s 1 (y ∘ Fin.succEmb (s + 1))).2 =
          fun _ => y (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg y (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      have hx2 : (bitSplitEquiv s 1 (x ∘ Fin.succEmb (s + 1))).2 =
          fun _ => x (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      rw [harg, hy2, hx2]
    · rw [ite_eq_right hc]
      split_ifs with h0 hs
      · exact absurd (hiff.mp ⟨h0, hs⟩) hc
      · rfl
      · rfl
  let flipLast : (Fin (s + 2) → Bool) → (Fin (s + 2) → Bool) :=
    fun v => Function.update v (Fin.last (s + 1)) (xor (v (Fin.last (s + 1))) (v 0))
  have hflip_inv : Function.Involutive flipLast := by
    intro v
    funext j
    by_cases hj : j = Fin.last (s + 1)
    · subst hj; simp [flipLast]
    · simp [flipLast, Function.update_of_ne hj]
  have hflip_split (v : Fin (s + 2) → Bool) :
      (bitSplitEquiv (s + 1) 1 (flipLast v)).1 = (bitSplitEquiv (s + 1) 1 v).1 := by
    funext i
    simp only [bitSplitEquiv_apply, flipLast]
    exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
  have hmul_rz (a b : ℝ) : matRz a * matRz b = matRz (a + b) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matRz_apply, Matrix.mul_apply, ← Complex.exp_add] <;>
      congr 1 <;> ring
  have hx_rz_x (r : ℝ) : matX * matRz r * matX = matRz (-r) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matX_apply, matRz_apply, Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  apply Subtype.ext
  ext y x
  rw [multiplexorRz_eq, multiplexor_apply]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul]
  have hcn_left (A : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (u v) :
      ((cn0 : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) * A) u v = A (flipLast u) v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipLast u)]
    · rw [hcn0_apply]; change (if u = flipLast (flipLast u) then 1 else 0) * _ = _
      rw [hflip_inv u]; simp
    · intro z _ hz
      have hne : u ≠ flipLast z := fun h => hz (by rw [h, hflip_inv z])
      simp [hcn0_apply, flipLast, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcn_right (A : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (u v) :
      (A * (cn0 : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ)) u v = A u (flipLast v) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipLast v)]
    · rw [hcn0_apply]; simp [flipLast]
    · intro z _ hz
      simp [hcn0_apply, flipLast, hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply]
  simp only [hcn_right, hcn_left, hsucc_mux, hflip_split]
  by_cases hc : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 x).1
  · rw [ite_eq_left hc]
    have hdiag_mux (γ : (Fin s → Bool) → ℝ) (u v : Fin (s + 2) → Bool) :
        (bitSplitEquiv (s + 1) 1 u).1 = (bitSplitEquiv (s + 1) 1 v).1 →
        (gateRz (γ fun i => v i.succ.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => u (Fin.last (s + 1))) (fun _ => v (Fin.last (s + 1))) =
        if u (Fin.last (s + 1)) = v (Fin.last (s + 1)) then
          matRz (γ fun i => v i.succ.castSucc) (if v (Fin.last (s + 1)) then 1 else 0)
            (if v (Fin.last (s + 1)) then 1 else 0)
        else 0 := by
      intro _
      rw [hrz_entry]
      cases hu : u (Fin.last (s + 1)) <;> cases hv : v (Fin.last (s + 1)) <;>
        simp [matRz_apply]
    rw [Finset.sum_eq_single x]
    · simp only [hc, ↓reduceIte]
      have hfl_arg : (fun i : Fin s => flipLast x i.succ.castSucc) =
          (fun i : Fin s => x i.succ.castSucc) := by
        funext i; exact Function.update_of_ne (Fin.castSucc_ne_last i.succ) _ _
      have hy0 : y 0 = x 0 := by
        have hcast : Fin.castAdd 1 (0 : Fin (s + 1)) = 0 := Fin.ext rfl
        simpa [bitSplitEquiv_apply, hcast] using congrFun hc 0
      have hcons : (bitSplitEquiv (s + 1) 1 x).1 =
          Fin.cons (x 0) (fun i : Fin s => x i.succ.castSucc) := by
        funext k
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [bitSplitEquiv_apply]; exact congrArg x (Fin.ext rfl)
        · rw [bitSplitEquiv_apply]; exact congrArg x (Fin.ext rfl)
      have hylast : (bitSplitEquiv (s + 1) 1 y).2 = fun _ => y (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg y (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      have hxlast : (bitSplitEquiv (s + 1) 1 x).2 = fun _ => x (Fin.last (s + 1)) := by
        funext j; fin_cases j; rw [bitSplitEquiv_apply]
        exact congrArg x (Fin.ext (by simp [Fin.natAdd, Fin.last]))
      rw [hcons, hylast, hxlast, hrz_entry, hfl_arg, hrz_entry, hrz_entry]
      simp only [flipLast, Function.update_self, hy0]
      cases hx0 : x 0 <;> cases hyl : y (Fin.last (s + 1)) <;> cases hxl : x (Fin.last (s + 1)) <;>
        simp only [matRz_apply, Bool.false_eq_true, ↓reduceIte, Fin.isValue, bne_self_eq_false,
          Bool.bne_false, Bool.bne_true, Bool.not_false, zero_ne_one, one_ne_zero,
          zero_mul, ← Complex.exp_add]
      all_goals
        congr 1; dsimp only [α, β]; push_cast; ring
    · intro z _ hz
      by_cases hzx : (bitSplitEquiv (s + 1) 1 z).1 = (bitSplitEquiv (s + 1) 1 x).1
      · rw [ite_eq_left hzx, hdiag_mux α z x hzx]
        have hzl : z (Fin.last (s + 1)) ≠ x (Fin.last (s + 1)) := by
          intro hlast; apply hz
          rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self x, hlast]
          congr 1; funext i
          have hi := congrFun hzx i
          have hcast : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
          simpa [bitSplitEquiv_apply, Fin.init, hcast] using hi
        simp [hzl]
      · simp [hzx]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  · rw [ite_eq_right hc]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : (bitSplitEquiv (s + 1) 1 y).1 = (bitSplitEquiv (s + 1) 1 z).1
    · have h2 : (bitSplitEquiv (s + 1) 1 z).1 ≠ (bitSplitEquiv (s + 1) 1 x).1 :=
        fun h2 => hc (h1.trans h2)
      simp [h2]
    · simp [h1]

/-- **Lemma 1 (`CZ` peeling form, `main.tex:199-255, 868-870`)**: Any `s`-control `multiplexorRy`
(`s ≥ 1`) factors as `CZ_{0, s} * Circuit.matrix C` where `C` uses only single-qubit and `CZ`
gates with `czCount C ≤ 2^s - 1`. -/
theorem lemma_1_multiplexorRy_cz_left {s : ℕ} (hs : 1 ≤ s) (θ : (Fin s → Bool) → ℝ) :
    ∃ C : Circuit (s + 1), IsSingleOrCZ C ∧ czCount C ≤ 2 ^ s - 1 ∧
      multiplexorRy θ =
        place (wire2 ⟨0, by omega⟩ (Fin.last s) (by simp [Fin.ext_iff]; omega)) cz *
          Circuit.matrix C := by
  induction s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      let α : ℝ := (θ (fun _ => false) + θ (fun _ => true)) / 2
      let β : ℝ := (θ (fun _ => false) - θ (fun _ => true)) / 2
      let e01 : Fin 2 ↪ Fin 2 := wire2 (0 : Fin 2) (Fin.last 1) (by decide)
      let C : Circuit 2 := [⟨1, gateRy α, wire1 1⟩, ⟨2, cz, e01⟩, ⟨1, gateRy β, wire1 1⟩]
      refine ⟨C, ?_, ?_, ?_⟩
      · rw [isSingleOrCZ_iff]
        intro g hg
        simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
      · simp [C]
      · have hstep := multiplexorRy_step_cz (s := 0) θ
        dsimp only at hstep
        have hmux0 (r : (Fin 0 → Bool) → ℝ) :
            place (Fin.succEmb 1) (multiplexorRy r) =
              place (wire1 (1 : Fin 2)) (gateRy (r Fin.elim0)) := by
          apply Subtype.ext
          ext y x
          rw [place_apply, place_apply, multiplexorRy_eq, multiplexor_apply]
          have hiff : (∀ j : Fin 2, (¬∃ i : Fin 1, Fin.succEmb 1 i = j) → y j = x j) ↔
              (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → y j = x j) := by
            constructor <;> intro h j hj <;> apply h j <;> intro ⟨i, hi⟩ <;> fin_cases i
            · exact hj ⟨0, by simpa [wire1_apply] using hi⟩
            · exact hj ⟨0, by simpa [wire1_apply] using hi⟩
          rw [if_congr hiff rfl rfl]
          by_cases h0 : ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → y j = x j
          · rw [ite_eq_left h0, ite_eq_left h0]
            have hsp : (bitSplitEquiv 0 1 (y ∘ Fin.succEmb 1)).1 =
                (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).1 := by funext i; exact Fin.elim0 i
            rw [ite_eq_left hsp]
            have harg : (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).1 = Fin.elim0 := by
              funext i; exact Fin.elim0 i
            have hy2 : (bitSplitEquiv 0 1 (y ∘ Fin.succEmb 1)).2 = y ∘ wire1 (1 : Fin 2) := by
              funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
            have hx2 : (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).2 = x ∘ wire1 (1 : Fin 2) := by
              funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
            rw [harg, hy2, hx2]
          · rw [ite_eq_right h0, ite_eq_right h0]
        rw [hstep, hmux0, hmux0]
        have hα : (θ (Fin.cons false Fin.elim0) + θ (Fin.cons true Fin.elim0)) / 2 = α := by
          dsimp only [α]; congr 2 <;> (congr 1; funext i; fin_cases i; rfl)
        have hβ : (θ (Fin.cons false Fin.elim0) - θ (Fin.cons true Fin.elim0)) / 2 = β := by
          dsimp only [β]; congr 2 <;> (congr 1; funext i; fin_cases i; rfl)
        rw [hα, hβ]
        simp only [C, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
          mul_assoc]
        rfl
    | succ m =>
      let α : (Fin (m + 1) → Bool) → ℝ := fun c => (θ (Fin.cons false c) + θ (Fin.cons true c)) / 2
      let β : (Fin (m + 1) → Bool) → ℝ := fun c => (θ (Fin.cons false c) - θ (Fin.cons true c)) / 2
      obtain ⟨Cα, hCα, hcntα, hmatα⟩ := ih (by omega) α
      obtain ⟨Cβ0, hCβ0, hcntβ0, hmatβ0⟩ := ih (by omega) (fun c => -(β c))
      obtain ⟨Cβ, hCβ, hcntβ, hmatβ_star⟩ := star_circuit_cz hCβ0
      let cz_sub := place (wire2 (0 : Fin (m + 2)) (Fin.last (m + 1)) (by simp [Fin.ext_iff])) cz
      have hmatβ : multiplexorRy β = Circuit.matrix Cβ * cz_sub := by
        have h1 := congrArg star hmatβ0
        rw [star_multiplexorRy, star_mul, place_star, star_cz, ← hmatβ_star] at h1
        have hneg : (fun c => - -(β c)) = β := by funext c; ring
        rwa [hneg] at h1
      let cz0 := place (wire2 (0 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])) cz
      let C : Circuit (m + 3) :=
        Cα.mapWires (Fin.succEmb (m + 2)) ++
          [⟨2, cz, wire2 (0 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])⟩] ++
          Cβ.mapWires (Fin.succEmb (m + 2))
      refine ⟨C, ?_, ?_, ?_⟩
      · rw [isSingleOrCZ_iff]
        intro g hg
        simp only [C, List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · exact (isSingleOrCZ_iff _).mp (mapWires_isSingleOrCZ (Fin.succEmb (m + 2)) hCα) g hg
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (isSingleOrCZ_iff _).mp (mapWires_isSingleOrCZ (Fin.succEmb (m + 2)) hCβ) g hg
      · simp only [C, czCount_append, czCount_cons, czCount_nil, ↓reduceIte, add_zero,
          mapWires_czCount]
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
        omega
      · have hstep := multiplexorRy_step_cz θ
        dsimp only at hstep
        rw [hstep, hmatα, hmatβ, map_mul, map_mul]
        simp only [C, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          PlacedGate.matrix, circuit_matrix_mapWires_eq_place]
        have hcomm : place (Fin.succEmb (m + 2)) cz_sub * cz0 =
            cz0 * place (Fin.succEmb (m + 2)) cz_sub :=
          isDiagonalGate_commute (isDiagonalGate_place _ (isDiagonalGate_place _ isDiagonalGate_cz))
            (isDiagonalGate_place _ isDiagonalGate_cz)
        have hsq : place (Fin.succEmb (m + 2)) cz_sub *
            place (Fin.succEmb (m + 2)) cz_sub = 1 := by
          rw [← map_mul, ← map_mul, cz_mul_self, map_one, map_one]
        calc
          cz0 * (place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                place (Fin.succEmb (m + 2)) cz_sub) * cz0 *
              (place (Fin.succEmb (m + 2)) cz_sub *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα))
              = cz0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                  (place (Fin.succEmb (m + 2)) cz_sub * cz0) *
                  place (Fin.succEmb (m + 2)) cz_sub *
                  place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by simp only [mul_assoc]
          _ = cz0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                (cz0 * place (Fin.succEmb (m + 2)) cz_sub) *
                place (Fin.succEmb (m + 2)) cz_sub *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by rw [hcomm]
          _ = cz0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) * cz0 *
                (place (Fin.succEmb (m + 2)) cz_sub * place (Fin.succEmb (m + 2)) cz_sub) *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by simp only [mul_assoc]
          _ = cz0 * (place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                (cz0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cα))) := by
                rw [hsq, mul_one]; simp only [mul_assoc]

/-- **Lemma 1 (`CNOT` bound for `multiplexorRy`, `main.tex:253`)**: Any `s`-control `multiplexorRy`
can be synthesized by at most `2^s` `CNOT` gates. -/
theorem lemma_1_multiplexorRy_cnot_bound {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    ∃ C : Circuit (s + 1), IsSingleOrCNOT C ∧ cnotCount C ≤ 2 ^ s ∧
      Circuit.matrix C = multiplexorRy θ := by
  have cz_to_cnot {n : ℕ} (D : Circuit n) (hD : IsSingleOrCZ D) :
      ∃ E : Circuit n, IsSingleOrCNOT E ∧ cnotCount E = czCount D ∧
        Circuit.matrix E = Circuit.matrix D := by
    induction D with
    | nil => exact ⟨[], by simp [isSingleOrCNOT_iff], by simp, rfl⟩
    | cons g rest ih =>
      rw [isSingleOrCZ_iff] at hD
      obtain ⟨E, hE, hcnt, hmat⟩ := ih ((isSingleOrCZ_iff _).mpr fun x hx =>
        hD x (List.mem_cons_of_mem g hx))
      rw [Circuit.matrix_cons, czCount_cons]
      rcases hD g List.mem_cons_self with h1 | ⟨h2, hcz⟩
      · rcases g with ⟨a, G, e⟩
        dsimp only at h1; subst h1
        refine ⟨⟨1, G, e⟩ :: E, ?_, ?_, ?_⟩
        · rw [isSingleOrCNOT_iff] at hE ⊢
          intro x hx; rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact hE x hx
        · simp [hcnt]
        · simp [Circuit.matrix_cons, hmat]
      · rcases g with ⟨a, G, e⟩
        dsimp only at h2 hcz; subst h2; dsimp only at hcz; subst hcz
        let H1 : PlacedGate n := ⟨1, Gate.hadamard, wire1 (e 1)⟩
        let CN : PlacedGate n := ⟨2, Gate.cnot, e⟩
        refine ⟨H1 :: CN :: H1 :: E, ?_, ?_, ?_⟩
        · rw [isSingleOrCNOT_iff] at hE ⊢
          intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hx
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact hE x hx
        · simp [hcnt, H1, CN]
        · simp only [Circuit.matrix_cons, PlacedGate.matrix, hmat, H1, CN]
          have h1 : place (wire1 (e 1)) Gate.hadamard =
              place e (kroneckerGate 1 Gate.hadamard) := by
            rw [kroneckerGate_eq_place_mul_place, MonoidHom.map_one, one_mul, place_comp_emb]
            refine congrArg (fun f => place f Gate.hadamard) ?_
            ext i; fin_cases i; simp [wire1_apply]
          rw [h1, cz_eq_hadamard_cnot_hadamard, map_mul, map_mul]
          simp only [mul_assoc]
  cases s with
  | zero =>
    refine ⟨[⟨1, gateRy (θ Fin.elim0), wire1 0⟩], ?_, by simp, ?_⟩
    · rw [isSingleOrCNOT_iff]; intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact Or.inl rfl
    · apply Subtype.ext; ext y x
      simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, place_apply,
        multiplexorRy_eq, multiplexor_apply]
      have h0 : ∀ j : Fin 1, (¬∃ i : Fin 1, wire1 (0 : Fin 1) i = j) → y j = x j := by
        intro j hj; fin_cases j; exact absurd ⟨0, wire1_apply 0 0⟩ hj
      have hsp : (bitSplitEquiv 0 1 y).1 = (bitSplitEquiv 0 1 x).1 := by funext i; exact Fin.elim0 i
      rw [ite_eq_left h0, ite_eq_left hsp]
      have harg : (bitSplitEquiv 0 1 x).1 = Fin.elim0 := by funext i; exact Fin.elim0 i
      have hy2 : (bitSplitEquiv 0 1 y).2 = y ∘ wire1 (0 : Fin 1) := by
        funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
      have hx2 : (bitSplitEquiv 0 1 x).2 = x ∘ wire1 (0 : Fin 1) := by
        funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
      rw [harg, hy2, hx2]
  | succ k =>
    obtain ⟨C, hC, hcnt, hmat⟩ := lemma_1_multiplexorRy_cz_left (s := k + 1) (by omega) θ
    let C' : Circuit (k + 2) :=
      C ++ [⟨2, cz, wire2 (0 : Fin (k + 2)) (Fin.last (k + 1)) (by simp [Fin.ext_iff])⟩]
    have hC' : IsSingleOrCZ C' := by
      rw [isSingleOrCZ_iff] at hC ⊢
      intro g hg; rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hC g hg
      · exact Or.inr ⟨rfl, rfl⟩
    obtain ⟨E, hE, hEcnt, hEmat⟩ := cz_to_cnot C' hC'
    refine ⟨E, hE, ?_, ?_⟩
    · rw [hEcnt]
      simp only [C', czCount_append, czCount_cons, czCount_nil, ↓reduceIte, add_zero]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · rw [hEmat, hmat]
      simp [C', Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix]

/-- **Lemma 1 (`CNOT` peeling form for `multiplexorRz`, `main.tex:199-255`)**: Any `s`-control
`multiplexorRz` (`s ≥ 1`) factors as `CNOT_{0, s} * Circuit.matrix C` with
`cnotCount C ≤ 2^s - 1`. -/
theorem lemma_1_multiplexorRz_cnot_left {s : ℕ} (hs : 1 ≤ s) (θ : (Fin s → Bool) → ℝ) :
    ∃ C : Circuit (s + 1), IsSingleOrCNOT C ∧ cnotCount C ≤ 2 ^ s - 1 ∧
      multiplexorRz θ =
        place (wire2 ⟨0, by omega⟩ (Fin.last s) (by simp [Fin.ext_iff]; omega)) Gate.cnot *
          Circuit.matrix C := by
  induction s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      let α : ℝ := (θ (fun _ => false) + θ (fun _ => true)) / 2
      let β : ℝ := (θ (fun _ => false) - θ (fun _ => true)) / 2
      let e01 : Fin 2 ↪ Fin 2 := wire2 (0 : Fin 2) (Fin.last 1) (by decide)
      let C : Circuit 2 := [⟨1, gateRz α, wire1 1⟩, ⟨2, Gate.cnot, e01⟩, ⟨1, gateRz β, wire1 1⟩]
      refine ⟨C, ?_, ?_, ?_⟩
      · rw [isSingleOrCNOT_iff]
        intro g hg
        simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
      · simp [C]
      · have hstep := multiplexorRz_step_cnot (s := 0) θ
        dsimp only at hstep
        have hmux0 (r : (Fin 0 → Bool) → ℝ) :
            place (Fin.succEmb 1) (multiplexorRz r) =
              place (wire1 (1 : Fin 2)) (gateRz (r Fin.elim0)) := by
          apply Subtype.ext; ext y x
          rw [place_apply, place_apply, multiplexorRz_eq, multiplexor_apply]
          have hiff : (∀ j : Fin 2, (¬∃ i : Fin 1, Fin.succEmb 1 i = j) → y j = x j) ↔
              (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → y j = x j) := by
            constructor <;> intro h j hj <;> apply h j <;> intro ⟨i, hi⟩ <;> fin_cases i
            · exact hj ⟨0, by simpa [wire1_apply] using hi⟩
            · exact hj ⟨0, by simpa [wire1_apply] using hi⟩
          rw [if_congr hiff rfl rfl]
          by_cases h0 : ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → y j = x j
          · rw [ite_eq_left h0, ite_eq_left h0]
            have hsp : (bitSplitEquiv 0 1 (y ∘ Fin.succEmb 1)).1 =
                (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).1 := by funext i; exact Fin.elim0 i
            rw [ite_eq_left hsp]
            have harg : (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).1 = Fin.elim0 := by
              funext i; exact Fin.elim0 i
            have hy2 : (bitSplitEquiv 0 1 (y ∘ Fin.succEmb 1)).2 = y ∘ wire1 (1 : Fin 2) := by
              funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
            have hx2 : (bitSplitEquiv 0 1 (x ∘ Fin.succEmb 1)).2 = x ∘ wire1 (1 : Fin 2) := by
              funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
            rw [harg, hy2, hx2]
          · rw [ite_eq_right h0, ite_eq_right h0]
        rw [hstep, hmux0, hmux0]
        have hα : (θ (Fin.cons false Fin.elim0) + θ (Fin.cons true Fin.elim0)) / 2 = α := by
          dsimp only [α]; congr 2 <;> (congr 1; funext i; fin_cases i; rfl)
        have hβ : (θ (Fin.cons false Fin.elim0) - θ (Fin.cons true Fin.elim0)) / 2 = β := by
          dsimp only [β]; congr 2 <;> (congr 1; funext i; fin_cases i; rfl)
        rw [hα, hβ]
        simp only [C, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
          mul_assoc]
        rfl
    | succ m =>
      let α : (Fin (m + 1) → Bool) → ℝ := fun c => (θ (Fin.cons false c) + θ (Fin.cons true c)) / 2
      let β : (Fin (m + 1) → Bool) → ℝ := fun c => (θ (Fin.cons false c) - θ (Fin.cons true c)) / 2
      obtain ⟨Cα, hCα, hcntα, hmatα⟩ := ih (by omega) α
      obtain ⟨Cβ0, hCβ0, hcntβ0, hmatβ0⟩ := ih (by omega) (fun c => -(β c))
      obtain ⟨Cβ, hCβ, hcntβ, hmatβ_star⟩ := star_circuit_cnot hCβ0
      let cn_sub := place (wire2 (0 : Fin (m + 2)) (Fin.last (m + 1)) (by simp [Fin.ext_iff]))
        Gate.cnot
      have hmatβ : multiplexorRz β = Circuit.matrix Cβ * cn_sub := by
        have h1 := congrArg star hmatβ0
        rw [star_multiplexorRz, star_mul, place_star, star_cnot, ← hmatβ_star] at h1
        have hneg : (fun c => - -(β c)) = β := by funext c; ring
        rwa [hneg] at h1
      let cn0 :=
        place (wire2 (0 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])) Gate.cnot
      let C : Circuit (m + 3) :=
        Cα.mapWires (Fin.succEmb (m + 2)) ++
          [⟨2, Gate.cnot, wire2 (0 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])⟩] ++
          Cβ.mapWires (Fin.succEmb (m + 2))
      refine ⟨C, ?_, ?_, ?_⟩
      · rw [isSingleOrCNOT_iff]
        intro g hg
        simp only [C, List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · exact (isSingleOrCNOT_iff _).mp (mapWires_isSingleOrCNOT (Fin.succEmb (m + 2)) hCα) g hg
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (isSingleOrCNOT_iff _).mp (mapWires_isSingleOrCNOT (Fin.succEmb (m + 2)) hCβ) g hg
      · simp only [C, cnotCount_append, cnotCount_cons, cnotCount_nil, ↓reduceIte, add_zero,
          mapWires_cnotCount]
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
        omega
      · have hstep := multiplexorRz_step_cnot θ
        dsimp only at hstep
        rw [hstep, hmatα, hmatβ, map_mul, map_mul]
        simp only [C, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          PlacedGate.matrix, circuit_matrix_mapWires_eq_place]
        have hcomm : place (Fin.succEmb (m + 2)) cn_sub * cn0 =
            cn0 * place (Fin.succEmb (m + 2)) cn_sub := by
          have hcn_emb (q : Fin (m + 3)) (hq : q ≠ Fin.last (m + 2)) :
              place (wire2 q (Fin.last (m + 2)) hq) Gate.cnot =
              place (wire1 (Fin.last (m + 2))) Gate.hadamard *
                place (wire2 q (Fin.last (m + 2)) hq) cz *
                place (wire1 (Fin.last (m + 2))) Gate.hadamard := by
            have hh : place (wire1 (Fin.last (m + 2))) Gate.hadamard =
                place (wire2 q (Fin.last (m + 2)) hq) (kroneckerGate 1 Gate.hadamard) := by
              rw [kroneckerGate_eq_place_mul_place, MonoidHom.map_one, one_mul, place_comp_emb]
              refine congrArg (fun f => place f Gate.hadamard) ?_
              ext i; fin_cases i; simp [wire1_apply]
            rw [hh, ← map_mul, ← map_mul, cz_eq_hadamard_cnot_hadamard]
            have hhh : kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard = 1 := by
              rw [kroneckerGate_mul, mul_one, Gate.hadamard_mul_self, kroneckerGate_one]
            congr 1
            calc
              Gate.cnot = 1 * Gate.cnot * 1 := by simp
              _ = (kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard) * Gate.cnot *
                    (kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard) := by rw [hhh]
              _ = kroneckerGate 1 Gate.hadamard *
                    (kroneckerGate 1 Gate.hadamard * Gate.cnot * kroneckerGate 1 Gate.hadamard) *
                    kroneckerGate 1 Gate.hadamard := by simp only [mul_assoc]
          have hsub_eq : place (Fin.succEmb (m + 2)) cn_sub =
              place (wire2 (1 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff]))
                Gate.cnot := by
            dsimp only [cn_sub]; rw [place_comp_emb]
            refine congrArg (fun f => place f Gate.cnot) ?_
            ext i; fin_cases i <;> simp [Fin.last]
          have hH2 : place (wire1 (Fin.last (m + 2))) Gate.hadamard *
              place (wire1 (Fin.last (m + 2))) Gate.hadamard = 1 := by
            rw [← map_mul, Gate.hadamard_mul_self, map_one]
          let Hlast := place (wire1 (Fin.last (m + 2))) Gate.hadamard
          let cz1 := place (wire2 (1 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])) cz
          let cz0' := place (wire2 (0 : Fin (m + 3)) (Fin.last (m + 2)) (by simp [Fin.ext_iff])) cz
          have hcz_comm : cz1 * cz0' = cz0' * cz1 :=
            isDiagonalGate_commute (isDiagonalGate_place _ isDiagonalGate_cz)
              (isDiagonalGate_place _ isDiagonalGate_cz)
          dsimp only [cn0]
          rw [hsub_eq, hcn_emb 1 (by simp [Fin.ext_iff]), hcn_emb 0 (by simp [Fin.ext_iff])]
          change Hlast * cz1 * Hlast * (Hlast * cz0' * Hlast) =
            Hlast * cz0' * Hlast * (Hlast * cz1 * Hlast)
          calc
            Hlast * cz1 * Hlast * (Hlast * cz0' * Hlast)
                = Hlast * cz1 * (Hlast * Hlast) * cz0' * Hlast := by simp only [mul_assoc]
            _ = Hlast * (cz1 * cz0') * Hlast := by rw [hH2, mul_one]; simp only [mul_assoc]
            _ = Hlast * (cz0' * cz1) * Hlast := by rw [hcz_comm]
            _ = Hlast * cz0' * (Hlast * Hlast) * cz1 * Hlast := by
                  rw [hH2, mul_one]; simp only [mul_assoc]
            _ = Hlast * cz0' * Hlast * (Hlast * cz1 * Hlast) := by simp only [mul_assoc]
        have hsq : place (Fin.succEmb (m + 2)) cn_sub *
            place (Fin.succEmb (m + 2)) cn_sub = 1 := by
          rw [← map_mul, ← map_mul, cnot_mul_self, map_one, map_one]
        calc
          cn0 * (place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                place (Fin.succEmb (m + 2)) cn_sub) * cn0 *
              (place (Fin.succEmb (m + 2)) cn_sub *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα))
              = cn0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                  (place (Fin.succEmb (m + 2)) cn_sub * cn0) *
                  place (Fin.succEmb (m + 2)) cn_sub *
                  place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by simp only [mul_assoc]
          _ = cn0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                (cn0 * place (Fin.succEmb (m + 2)) cn_sub) *
                place (Fin.succEmb (m + 2)) cn_sub *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by rw [hcomm]
          _ = cn0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) * cn0 *
                (place (Fin.succEmb (m + 2)) cn_sub * place (Fin.succEmb (m + 2)) cn_sub) *
                place (Fin.succEmb (m + 2)) (Circuit.matrix Cα) := by simp only [mul_assoc]
          _ = cn0 * (place (Fin.succEmb (m + 2)) (Circuit.matrix Cβ) *
                (cn0 * place (Fin.succEmb (m + 2)) (Circuit.matrix Cα))) := by
                rw [hsq, mul_one]; simp only [mul_assoc]

/-- **Lemma 1 (`CNOT` bound for `multiplexorRz`, `main.tex:253`)**: Any `s`-control `multiplexorRz`
can be synthesized by at most `2^s` `CNOT` gates. -/
theorem lemma_1_multiplexorRz_cnot_bound {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    ∃ C : Circuit (s + 1), IsSingleOrCNOT C ∧ cnotCount C ≤ 2 ^ s ∧
      Circuit.matrix C = multiplexorRz θ := by
  cases s with
  | zero =>
    refine ⟨[⟨1, gateRz (θ Fin.elim0), wire1 0⟩], ?_, by simp, ?_⟩
    · rw [isSingleOrCNOT_iff]; intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact Or.inl rfl
    · apply Subtype.ext; ext y x
      simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, place_apply,
        multiplexorRz_eq, multiplexor_apply]
      have h0 : ∀ j : Fin 1, (¬∃ i : Fin 1, wire1 (0 : Fin 1) i = j) → y j = x j := by
        intro j hj; fin_cases j; exact absurd ⟨0, wire1_apply 0 0⟩ hj
      have hsp : (bitSplitEquiv 0 1 y).1 = (bitSplitEquiv 0 1 x).1 := by funext i; exact Fin.elim0 i
      rw [ite_eq_left h0, ite_eq_left hsp]
      have harg : (bitSplitEquiv 0 1 x).1 = Fin.elim0 := by funext i; exact Fin.elim0 i
      have hy2 : (bitSplitEquiv 0 1 y).2 = y ∘ wire1 (0 : Fin 1) := by
        funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
      have hx2 : (bitSplitEquiv 0 1 x).2 = x ∘ wire1 (0 : Fin 1) := by
        funext i; fin_cases i; rw [bitSplitEquiv_apply]; simp [wire1_apply, Fin.natAdd]
      rw [harg, hy2, hx2]
  | succ k =>
    obtain ⟨C, hC, hcnt, hmat⟩ := lemma_1_multiplexorRz_cnot_left (s := k + 1) (by omega) θ
    refine ⟨C ++
      [⟨2, Gate.cnot, wire2 (0 : Fin (k + 2)) (Fin.last (k + 1)) (by simp [Fin.ext_iff])⟩],
      ?_, ?_, ?_⟩
    · rw [isSingleOrCNOT_iff] at hC ⊢
      intro g hg; rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hC g hg
      · exact Or.inr ⟨rfl, rfl⟩
    · simp only [cnotCount_append, cnotCount_cons, cnotCount_nil, ↓reduceIte, add_zero]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · rw [hmat]; simp [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
        PlacedGate.matrix]

/-- Every `IsSingleOrCZ` circuit with `czCount C ≤ k` is synthesizable by `2 * k` `SQiSW` gates. -/
theorem synthesizableBySQiSW_of_isSingleOrCZ {n : ℕ} {C : Circuit n} (hC : IsSingleOrCZ C) :
    SynthesizableBySQiSW n (2 * czCount C) (Circuit.matrix C) := by
  induction C with
  | nil => simpa [Circuit.matrix_nil] using (synthesizableBySQiSW_one (n := n))
  | cons g rest ih =>
    rw [isSingleOrCZ_iff] at hC
    have hih := ih ((isSingleOrCZ_iff _).mpr fun x hx => hC x (List.mem_cons_of_mem g hx))
    rw [Circuit.matrix_cons, czCount_cons]
    rcases hC g List.mem_cons_self with h1 | ⟨h2, hcz⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1; subst h1
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, PlacedGate.matrix]
      have hg : SynthesizableBySQiSW n 0 (place e G) := by
        have hwire : e = wire1 (e 0) := by ext i; fin_cases i; simp [wire1_apply]
        rw [hwire]; exact synthesizableBySQiSW_place_single (e 0) G
      simpa using synthesizableBySQiSW_mul hih hg
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hcz; subst h2; dsimp only at hcz; subst hcz
      simp only [↓reduceIte, PlacedGate.matrix]
      have hg : SynthesizableBySQiSW n 2 (place e cz) :=
        synthesizableBySQiSW_place e synthesizableBySQiSW_two_cz
      have hmul := synthesizableBySQiSW_mul hih hg
      rwa [show 2 * czCount rest + 2 = 2 * (1 + czCount rest) by ring] at hmul

/-- Every `IsSingleOrCNOT` circuit with `cnotCount C ≤ k` is synthesizable by `2 * k` `SQiSW`
gates. -/
theorem synthesizableBySQiSW_of_isSingleOrCNOT {n : ℕ} {C : Circuit n} (hC : IsSingleOrCNOT C) :
    SynthesizableBySQiSW n (2 * cnotCount C) (Circuit.matrix C) := by
  induction C with
  | nil => simpa [Circuit.matrix_nil] using (synthesizableBySQiSW_one (n := n))
  | cons g rest ih =>
    rw [isSingleOrCNOT_iff] at hC
    have hih := ih ((isSingleOrCNOT_iff _).mpr fun x hx => hC x (List.mem_cons_of_mem g hx))
    rw [Circuit.matrix_cons, cnotCount_cons]
    rcases hC g List.mem_cons_self with h1 | ⟨h2, hcn⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1; subst h1
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, PlacedGate.matrix]
      have hg : SynthesizableBySQiSW n 0 (place e G) := by
        have hwire : e = wire1 (e 0) := by ext i; fin_cases i; simp [wire1_apply]
        rw [hwire]; exact synthesizableBySQiSW_place_single (e 0) G
      simpa using synthesizableBySQiSW_mul hih hg
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hcn; subst h2; dsimp only at hcn; subst hcn
      simp only [↓reduceIte, PlacedGate.matrix]
      have hg : SynthesizableBySQiSW n 2 (place e Gate.cnot) :=
        synthesizableBySQiSW_place e synthesizableBySQiSW_two_cnot
      have hmul := synthesizableBySQiSW_mul hih hg
      rwa [show 2 * cnotCount rest + 2 = 2 * (1 + cnotCount rest) by ring] at hmul

/-- **Optimization 1 of Theorem 2 (`main.tex:868-870`)**: Any `s`-control `multiplexorRy` (`s ≥ 1`)
factors as `CZ_{0, s} * U` where `U` uses at most `2^(s + 1) - 2` `SQiSW` gates. -/
theorem lemma_1_multiplexorRy_sqisw_peel {s : ℕ} (hs : 1 ≤ s) (θ : (Fin s → Bool) → ℝ) :
    ∃ U : Gate (s + 1), SynthesizableBySQiSW (s + 1) (2 ^ (s + 1) - 2) U ∧
      multiplexorRy θ =
        place (wire2 ⟨0, by omega⟩ (Fin.last s) (by simp [Fin.ext_iff]; omega)) cz * U := by
  obtain ⟨C, hC, hcnt, hmat⟩ := lemma_1_multiplexorRy_cz_left hs θ
  refine ⟨Circuit.matrix C, ?_, hmat⟩
  have h1 := synthesizableBySQiSW_of_isSingleOrCZ hC
  have hle : 2 * czCount C ≤ 2 ^ (s + 1) - 2 := by
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    omega
  exact synthesizableBySQiSW_le hle h1

/-- Any `s`-control `multiplexorRz` is synthesizable by at most `2^(s + 1)` `SQiSW` gates. -/
theorem lemma_1_multiplexorRz_sqisw_bound {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    SynthesizableBySQiSW (s + 1) (2 ^ (s + 1)) (multiplexorRz θ) := by
  obtain ⟨C, hC, hcnt, hmat⟩ := lemma_1_multiplexorRz_cnot_bound θ
  rw [← hmat]
  exact synthesizableBySQiSW_le (by rw [pow_succ']; omega)
    (synthesizableBySQiSW_of_isSingleOrCNOT hC)


attribute [nolint defsWithUnderscore] lastCtrlMultiplexor

end Papers.arxiv_2412_14828
