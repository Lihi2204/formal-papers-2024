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

public import Papers.arxiv_2411_01131.MultiControl
import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Hadamard-Walsh Transform and Finite Binary Norm Ansatz (Appendix B)

Formalizes Appendix B (`main.tex:478-528`) of arXiv:2411.01131:

- `hadamardLayerCircuit`, `hadamardLayerFull`: explicit `n`-qubit Hadamard-Walsh layer
  `H_W^{\otimes n}` (`n` single-qubit gates, `0` CNOTs, involutive).
- `walshHadamard_poly_support` (Theorem `theorem:Walsh_Hadamard_poly`, `main.tex:478-495`):
  `H_W^{\otimes n}` maps any degree-`χ` polynomial amplitude state onto basis states of
  `binaryNorm ≤ χ` with the exact Walsh-Hadamard amplitude formula.
- `fbnCleanCircuit`, `finiteBinaryNorm_statePrep` (Theorem `theorem Finite binary norm Ansatz`,
  `main.tex:499-522`): clean-ancilla preparation `A_ψ` of any real unit state with
  `binaryNorm ≤ 1` in exact `8n² + 15 - 22n` single-qubit gates,
  `6n² + 10 - 16n ≤ 6n² + 10 - 6n` CNOTs, and `n - 2` strict pure ancillas (`n ≥ 2`).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

/-! ### Helper Embeddings -/

private def waCastSuccEmb {N m : ℕ} (e : Fin (m + 1) ↪ Fin N) : Fin m ↪ Fin N where
  toFun i := e i.castSucc
  inj' _ _ h := Fin.castSucc_injective m (e.injective h)

@[simp]
private theorem waCastSuccEmb_apply {N m : ℕ} (e : Fin (m + 1) ↪ Fin N) (i : Fin m) :
    waCastSuccEmb e i = e i.castSucc := rfl

private def waPrefixEmb {N n : ℕ} (reg : Fin n ↪ Fin N) (k : ℕ) (hk : k ≤ n) :
    Fin k ↪ Fin N where
  toFun i := reg ⟨i.1, by omega⟩
  inj' _ _ h := Fin.ext (by
    have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; exact hv)

@[simp]
private theorem waPrefixEmb_apply {N n : ℕ} (reg : Fin n ↪ Fin N) (k : ℕ) (hk : k ≤ n)
    (i : Fin k) : waPrefixEmb reg k hk i = reg ⟨i.1, by omega⟩ := rfl

private def waShiftEmb {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) : Fin m ↪ Fin N where
  toFun i := ⟨offset + i.1, by omega⟩
  inj' _ _ hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp only at hv; omega)

@[simp]
private theorem waShiftEmb_apply {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) (i : Fin m) :
    waShiftEmb offset h i = ⟨offset + i.1, by omega⟩ := rfl

private theorem waDisj_prefix {N n m k₁ k₂ : ℕ} {reg : Fin n ↪ Fin N} {ancs : Fin m ↪ Fin N}
    (hdisj : ∀ i j, reg i ≠ ancs j) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ m) :
    ∀ i j, waPrefixEmb reg k₁ hk₁ i ≠ waPrefixEmb ancs k₂ hk₂ j :=
  fun i j ↦ hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-! ### Hadamard-Walsh Layer `H_W^{\otimes n}` -/

/-- Explicit `n`-qubit Hadamard-Walsh layer `H_W^{\otimes n}` placed on register `reg`. -/
noncomputable def hadamardLayerCircuit {N n : ℕ} (reg : Fin n ↪ Fin N) : Circuit N :=
  (List.finRange n).map fun i ↦ placeOne Gate.hadamard (reg i)

/-- Full-register `n`-qubit Hadamard-Walsh layer `H_W^{\otimes n}`. -/
noncomputable def hadamardLayerFull (n : ℕ) : Circuit n :=
  hadamardLayerCircuit (Function.Embedding.refl (Fin n))

theorem isOver_elementary_hadamardLayerCircuit {N n : ℕ} (reg : Fin n ↪ Fin N) :
    (hadamardLayerCircuit reg).IsOver elementaryGateSet := by
  intro g hg
  simp only [hadamardLayerCircuit, List.mem_map] at hg
  rcases hg with ⟨i, _, rfl⟩
  exact placeOne_mem_elementary _ _

theorem oneQubitCount_hadamardLayerCircuit {N n : ℕ} (reg : Fin n ↪ Fin N) :
    oneQubitCount (hadamardLayerCircuit reg) = n := by
  unfold hadamardLayerCircuit
  have hgen : ∀ l : List (Fin n),
      oneQubitCount (l.map fun i ↦ placeOne Gate.hadamard (reg i)) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  rw [hgen, List.length_finRange]

theorem cnotCount_hadamardLayerCircuit {N n : ℕ} (reg : Fin n ↪ Fin N) :
    cnotCount (hadamardLayerCircuit reg) = 0 := by
  unfold hadamardLayerCircuit
  have hgen : ∀ l : List (Fin n),
      cnotCount (l.map fun i ↦ placeOne Gate.hadamard (reg i)) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]
  exact hgen _

theorem hadamardLayerCircuit_zero {N : ℕ} (reg : Fin 0 ↪ Fin N) :
    hadamardLayerCircuit reg = [] := by
  simp [hadamardLayerCircuit]

theorem hadamardLayerCircuit_succ {N n : ℕ} (reg : Fin (n + 1) ↪ Fin N)
    (reg' : Fin n ↪ Fin N) (hreg' : ∀ i : Fin n, reg' i = reg i.castSucc) :
    hadamardLayerCircuit reg =
      hadamardLayerCircuit reg' ++ [placeOne Gate.hadamard (reg (Fin.last n))] := by
  simp only [hadamardLayerCircuit, List.finRange_succ_last, List.map_append, List.map_map,
    List.map_singleton]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [hreg' i]

private theorem sum_boolFun_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ y : Fin (n + 1) → Bool, f y =
      ∑ y' : Fin n → Bool,
        (f (Fin.snoc (α := fun _ ↦ Bool) y' false) +
          f (Fin.snoc (α := fun _ ↦ Bool) y' true)) := by
  rw [Finset.sum_add_distrib]
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
      invFun := fun y ↦ (fun i ↦ y i.castSucc, y (Fin.last n))
      left_inv := fun ⟨y', b⟩ ↦ by
        ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun y ↦ by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, add_comm]
  rw [Finset.sum_add_distrib]

theorem eval_hadamardLayerCircuit_ket {N n : ℕ} (reg : Fin n ↪ Fin N) (x : Fin N → Bool) :
    Circuit.eval (hadamardLayerCircuit reg) (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ∑ y : Fin n → Bool,
          ((-1 : ℂ) ^ (∑ i : Fin n, if x (reg i) && y i then 1 else 0)) •
            ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w) := by
  induction n with
  | zero =>
    simp only [hadamardLayerCircuit, List.finRange_zero, List.map_nil, Circuit.eval_nil, pow_zero,
      one_smul, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_zero]
    congr 1
  | succ n ih =>
    rw [hadamardLayerCircuit_succ reg (waCastSuccEmb reg) (fun _ ↦ rfl),
      Circuit.eval_append, ih (waCastSuccEmb reg)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_smul, map_sum, eval_placeHadamard_ket]
    rw [sum_boolFun_succ, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    set z : Fin N → Bool :=
      fun w ↦ if h : ∃ i : Fin n, waCastSuccEmb reg i = w then y' h.choose else x w
    have hnot_last : ¬∃ i : Fin n, waCastSuccEmb reg i = reg (Fin.last n) := by
      rintro ⟨i, hi⟩
      rw [waCastSuccEmb_apply] at hi
      have := congrArg Fin.val (reg.injective hi)
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    have hupd (b : Bool) :
        Function.update z (reg (Fin.last n)) b =
          fun w ↦ if h : ∃ i : Fin (n + 1), reg i = w then
            Fin.snoc (α := fun _ ↦ Bool) y' b h.choose else x w := by
      funext w
      by_cases hw : w = reg (Fin.last n)
      · subst hw
        have hex : ∃ i : Fin (n + 1), reg i = reg (Fin.last n) := ⟨Fin.last n, rfl⟩
        rw [Function.update_self, dite_eq_left hex]
        have hch : hex.choose = Fin.last n := reg.injective hex.choose_spec
        rw [hch, Fin.snoc_last]
      · rw [Function.update_of_ne hw]
        by_cases hex : ∃ i : Fin (n + 1), reg i = w
        · rw [dite_eq_left hex]
          have hne_last : hex.choose ≠ Fin.last n := fun h ↦ hw (hex.choose_spec.symm.trans
            (congrArg reg h))
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne_last
          have hex' : ∃ i : Fin n, waCastSuccEmb reg i = w :=
            ⟨j, by rw [waCastSuccEmb_apply, hj, hex.choose_spec]⟩
          dsimp only [z]; rw [dite_eq_left hex']
          have hch' : hex'.choose = j := (waCastSuccEmb reg).injective
            (hex'.choose_spec.trans hex.choose_spec.symm |>.trans (congrArg reg hj.symm))
          rw [hch', ← hj, Fin.snoc_castSucc]
        · dsimp only [z]
          rw [dite_eq_right hex, dite_eq_right]
          rintro ⟨i, rfl⟩; exact hex ⟨i.castSucc, rfl⟩
    have hsum_snoc (b : Bool) :
        (∑ i : Fin (n + 1),
            if x (reg i) && Fin.snoc (α := fun _ ↦ Bool) y' b i then 1 else 0) =
          (∑ i : Fin n, if x (waCastSuccEmb reg i) && y' i then 1 else 0) +
            if x (reg (Fin.last n)) && b then 1 else 0 := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.snoc_castSucc]
    rw [dite_eq_right hnot_last, hupd false, hupd true, hsum_snoc false, hsum_snoc true,
      Bool.and_false, Bool.and_true]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, smul_add, smul_smul, pow_succ, pow_add]
    congr 1
    · congr 1; ring
    · by_cases hxl : x (reg (Fin.last n)) = true
      · simp only [hxl, ↓reduceIte, pow_one]; congr 1; ring
      · simp only [hxl, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]; congr 1; ring

theorem eval_hadamardLayerFull_ket {n : ℕ} (x : Fin n → Bool) :
    Circuit.eval (hadamardLayerFull n) (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ∑ y : Fin n → Bool,
          ((-1 : ℂ) ^ (∑ i : Fin n, if x i && y i then 1 else 0)) • ket y := by
  unfold hadamardLayerFull
  rw [eval_hadamardLayerCircuit_ket]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; congr 1; funext w
  have hex : ∃ i : Fin n, Function.Embedding.refl (Fin n) i = w := ⟨w, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg y hex.choose_spec

private theorem placeHadamard_involutive {N : ℕ} (w : Fin N) (ψ : Qubits N) :
    (placeOne Gate.hadamard w).eval ((placeOne Gate.hadamard w).eval ψ) = ψ := by
  have hket : ∀ x : Fin N → Bool,
      (placeOne Gate.hadamard w).eval ((placeOne Gate.hadamard w).eval (ket x)) = ket x := by
    intro x
    rw [eval_placeHadamard_ket, map_add, map_smul, map_smul, eval_placeHadamard_ket,
      eval_placeHadamard_ket]
    simp only [Function.update_idem, Function.update_self, Bool.false_eq_true, ↓reduceIte]
    have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    cases hx : x w
    · have hupd : Function.update x w false = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (ket x).ofLp z * (2 * hsq)
    · have hupd : Function.update x w true = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (ket x).ofLp z * (2 * hsq)
  have hdecomp : ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, map_smul, hket]

private theorem placeHadamard_comm {N : ℕ} {w₁ w₂ : Fin N} (hne : w₁ ≠ w₂) (ψ : Qubits N) :
    (placeOne Gate.hadamard w₁).eval ((placeOne Gate.hadamard w₂).eval ψ) =
      (placeOne Gate.hadamard w₂).eval ((placeOne Gate.hadamard w₁).eval ψ) := by
  have hket : ∀ x : Fin N → Bool,
      (placeOne Gate.hadamard w₁).eval ((placeOne Gate.hadamard w₂).eval (ket x)) =
        (placeOne Gate.hadamard w₂).eval ((placeOne Gate.hadamard w₁).eval (ket x)) := by
    intro x
    rw [eval_placeHadamard_ket, eval_placeHadamard_ket, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, eval_placeHadamard_ket, eval_placeHadamard_ket,
      eval_placeHadamard_ket, eval_placeHadamard_ket]
    simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm, smul_add, smul_smul]
    rw [Function.update_comm hne.symm false false x, Function.update_comm hne.symm false true x,
      Function.update_comm hne.symm true false x, Function.update_comm hne.symm true true x]
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdecomp : ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, map_smul, hket]

theorem eval_hadamardLayerCircuit_involutive {N n : ℕ} (reg : Fin n ↪ Fin N) (ψ : Qubits N) :
    Circuit.eval (hadamardLayerCircuit reg) (Circuit.eval (hadamardLayerCircuit reg) ψ) = ψ := by
  induction n generalizing ψ with
  | zero => simp [hadamardLayerCircuit]
  | succ n ih =>
    rw [hadamardLayerCircuit_succ reg (waCastSuccEmb reg) (fun _ ↦ rfl),
      Circuit.eval_append, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    have hcomm : ∀ φ : Qubits N,
        Circuit.eval (hadamardLayerCircuit (waCastSuccEmb reg))
          ((placeOne Gate.hadamard (reg (Fin.last n))).eval φ) =
        (placeOne Gate.hadamard (reg (Fin.last n))).eval
          (Circuit.eval (hadamardLayerCircuit (waCastSuccEmb reg)) φ) := by
      have hlist : ∀ (l : List (Fin n)) (φ : Qubits N),
          Circuit.eval (l.map fun i ↦ placeOne Gate.hadamard (waCastSuccEmb reg i))
            ((placeOne Gate.hadamard (reg (Fin.last n))).eval φ) =
          (placeOne Gate.hadamard (reg (Fin.last n))).eval
            (Circuit.eval (l.map fun i ↦ placeOne Gate.hadamard (waCastSuccEmb reg i)) φ) := by
        intro l
        induction l with
        | nil => intro φ; simp
        | cons a t iht =>
          intro φ
          simp only [List.map_cons, Circuit.eval_cons]
          have hne : waCastSuccEmb reg a ≠ reg (Fin.last n) := by
            intro h
            rw [waCastSuccEmb_apply] at h
            have := congrArg Fin.val (reg.injective h)
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          rw [placeHadamard_comm hne, iht]
      exact hlist (List.finRange n)
    rw [hcomm, ih, placeHadamard_involutive]

theorem eval_hadamardLayerFull_involutive (n : ℕ) (ψ : Qubits n) :
    Circuit.eval (hadamardLayerFull n) (Circuit.eval (hadamardLayerFull n) ψ) = ψ :=
  eval_hadamardLayerCircuit_involutive (Function.Embedding.refl (Fin n)) ψ

theorem eval_hadamardLayer_tensor {a n : ℕ} (reg : Fin n ↪ Fin (a + n))
    (hreg : ∀ i : Fin n, reg i = Fin.natAdd a i) (χ : Qubits n) :
    Circuit.eval (hadamardLayerCircuit reg) (tensorState (ketZero a) χ) =
      tensorState (ketZero a) (Circuit.eval (hadamardLayerFull n) χ) := by
  have hdec : χ = ∑ y : Fin n → Bool, χ.ofLp y • ket y := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  rw [tensorState_sum_right, map_sum, map_sum, tensorState_sum_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tensorState_smul_right, map_smul, map_smul, tensorState_smul_right]
  congr 1
  rw [ketZero_eq, tensorState_ket, eval_hadamardLayerCircuit_ket, eval_hadamardLayerFull_ket,
    tensorState_smul_right, tensorState_sum_right]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tensorState_smul_right, tensorState_ket]
  have harg : ∀ i : Fin n, joinBits (zeroBits a) y (reg i) = y i := fun i ↦ by
    rw [hreg i]; simp
  simp_rw [harg]
  congr 2; funext w
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) w
  · have hno : ¬∃ i : Fin n, reg i = Fin.castAdd n j := by
      rintro ⟨i, hi⟩
      rw [hreg i] at hi
      have hv := congrArg Fin.val hi; have := j.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    rw [dite_eq_right hno]; simp
  · have hex : ∃ j : Fin n, reg j = Fin.natAdd a i := ⟨i, hreg i⟩
    rw [dite_eq_left hex, reg.injective (hex.choose_spec.trans (hreg i).symm)]
    simp

/-! ### Theorem: Discrete Hadamard-Walsh Transform of Polynomial States (`main.tex:478-495`) -/

theorem walsh_monomial_zero_of_lt_binaryNorm {n q : ℕ} (a Δx : ℝ)
    (y : Fin n → Bool) (hy : q < binaryNorm y) :
    ∑ κ : Fin n → Bool,
      ((a + (bitsToNat κ : ℝ) * Δx : ℝ) : ℂ) ^ q *
        ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0)) = 0 := by
  let g : Option (Fin n) → (Fin n → Bool) → ℂ := fun s κ ↦
    match s with
    | none => (a : ℂ)
    | some j => if κ j then ((2 ^ (j : ℕ) : ℝ) * Δx : ℂ) else 0
  have hval (κ : Fin n → Bool) :
      ((a + (bitsToNat κ : ℝ) * Δx : ℝ) : ℂ) = ∑ s : Option (Fin n), g s κ := by
    rw [Fintype.sum_option, bitsToNat_eq_sum]
    push_cast
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hκ : κ j <;> simp [g, hκ]
  have hpow (κ : Fin n → Bool) :
      ((a + (bitsToNat κ : ℝ) * Δx : ℝ) : ℂ) ^ q =
        ∑ t : Fin q → Option (Fin n), ∏ r : Fin q, g (t r) κ := by
    rw [hval, Fintype.sum_pow]
  simp_rw [hpow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ y j = true
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ∃ r : Fin q, t r = some j
  have hcardS : S.card = binaryNorm y := by rw [binaryNorm_eq_sum, Finset.card_filter]
  have hcardT : T.card ≤ q := by
    let img : Finset (Option (Fin n)) := Finset.univ.image t
    have hsub : T.image some ⊆ img := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩
    calc T.card = (T.image some).card :=
          (Finset.card_image_of_injective T (Option.some_injective (Fin n))).symm
      _ ≤ img.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := by simp
  have hlt : T.card < S.card := by omega
  obtain ⟨j₀, hjS, hjT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hyj : y j₀ = true := (Finset.mem_filter.mp hjS).2
  have hnot_t : ∀ r : Fin q, t r ≠ some j₀ := fun r hr ↦
    hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr⟩)
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun κ ↦ Function.update κ j₀ (!κ j₀)
      invFun := fun κ ↦ Function.update κ j₀ (!κ j₀)
      left_inv := fun κ ↦ by
        funext j; by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun κ ↦ by
        funext j; by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  set F : (Fin n → Bool) → ℂ := fun κ ↦
    (∏ r : Fin q, g (t r) κ) * ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0))
  have hneg : ∀ κ : Fin n → Bool, F (flip κ) = -F κ := by
    intro κ
    have hprod : (∏ r : Fin q, g (t r) (flip κ)) = ∏ r : Fin q, g (t r) κ := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      cases htr : t r with
      | none => rfl
      | some j =>
        have hjne : j ≠ j₀ := fun h ↦ hnot_t r (by rw [htr, h])
        simp [g, flip, Function.update_of_ne hjne]
    have hpar : ((-1 : ℂ) ^ (∑ m : Fin n, if flip κ m && y m then 1 else 0)) =
        -((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest :
          (∑ m ∈ Finset.univ.erase j₀, if flip κ m && y m then 1 else 0) =
            ∑ m ∈ Finset.univ.erase j₀, if κ m && y m then 1 else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hrest, pow_add, pow_add]
      have hfl : flip κ j₀ = !κ j₀ := Function.update_self j₀ (!κ j₀) κ
      rw [hfl, hyj, Bool.and_true, Bool.and_true]
      cases hκ : κ j₀ <;> simp
    simp only [F, hprod, hpar, mul_neg]
  have hself : (∑ κ : Fin n → Bool, F κ) = -(∑ κ : Fin n → Bool, F κ) := by
    calc ∑ κ : Fin n → Bool, F κ
        = ∑ κ : Fin n → Bool, F (flip κ) :=
          (Fintype.sum_equiv flip (fun κ ↦ F (flip κ)) F (fun _ ↦ rfl)).symm
      _ = ∑ κ : Fin n → Bool, (-F κ) := Finset.sum_congr rfl fun κ _ ↦ hneg κ
      _ = -(∑ κ : Fin n → Bool, F κ) := Finset.sum_neg_distrib (f := F)
  have h2 : (2 : ℂ) * (∑ κ : Fin n → Bool, F κ) = 0 := by linear_combination hself
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Theorem (`theorem:Walsh_Hadamard_poly`, `main.tex:478-495`):
the Discrete Hadamard-Walsh transform `H_W^{\otimes n}` of any degree-`χ` polynomial amplitude
state on the affine coordinate grid `x_k = a + k Δx` is supported solely on computational basis
states with `binaryNorm y ≤ χ`, with the exact Walsh-Hadamard amplitude formula `β y`. -/
theorem walshHadamard_poly_support {n χ : ℕ} (a Δx : ℝ) (N_ψ : ℂ) (α : Fin (χ + 1) → ℂ) :
    let xgrid : (Fin n → Bool) → ℝ := fun k ↦ a + (bitsToNat k : ℝ) * Δx
    let ψ : Qubits n := WithLp.toLp 2 fun k ↦
      N_ψ⁻¹ * ∑ q : Fin (χ + 1), α q * (xgrid k : ℂ) ^ (q : ℕ)
    let β : (Fin n → Bool) → ℂ := fun y ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * N_ψ⁻¹ *
        ∑ q : Fin (χ + 1), ∑ κ : Fin n → Bool,
          α q * (xgrid κ : ℂ) ^ (q : ℕ) *
            ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0))
    (∀ y : Fin n → Bool, χ < binaryNorm y → β y = 0) ∧
    Circuit.eval (hadamardLayerFull n) ψ =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ binaryNorm y ≤ χ), β y • ket y := by
  intro xgrid ψ β
  have hvanish : ∀ y : Fin n → Bool, χ < binaryNorm y → β y = 0 := by
    intro y hy
    dsimp only [β]
    have hsum : ∑ q : Fin (χ + 1), ∑ κ : Fin n → Bool,
        α q * (xgrid κ : ℂ) ^ (q : ℕ) *
          ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hfactor :
          (∑ κ : Fin n → Bool,
            α q * (xgrid κ : ℂ) ^ (q : ℕ) *
              ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0))) =
          α q * ∑ κ : Fin n → Bool,
            (xgrid κ : ℂ) ^ (q : ℕ) *
              ((-1 : ℂ) ^ (∑ m : Fin n, if κ m && y m then 1 else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ ↦ by ring
      rw [hfactor, walsh_monomial_zero_of_lt_binaryNorm a Δx y (by have := q.2; omega), mul_zero]
    rw [hsum, mul_zero]
  refine ⟨hvanish, ?_⟩
  have hdecomp : ψ = ∑ κ : Fin n → Bool, ψ.ofLp κ • ket κ := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, eval_hadamardLayerFull_ket, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hall :
      (∑ y : Fin n → Bool,
        ∑ κ : Fin n → Bool,
          ψ.ofLp κ • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
            ((-1 : ℂ) ^ (∑ i : Fin n, if κ i && y i then 1 else 0)) • ket y) =
      ∑ y : Fin n → Bool, β y • ket y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    dsimp only [ψ, β]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hall]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
  have hgt : χ < binaryNorm y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy; exact hy
  rw [hvanish y hgt, zero_smul]

/-! ### Shared Finite Binary Norm Ansatz Theory -/

private theorem sqrt_mul_cos_arg (u v : ℝ) :
    Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (Complex.arg ((u : ℂ) + (v : ℂ) * Complex.I)) = u := by
  by_cases hz : (u : ℂ) + (v : ℂ) * Complex.I = 0
  · have hu : u = 0 := by simpa using congrArg Complex.re hz
    have hv : v = 0 := by simpa using congrArg Complex.im hz
    simp [hu, hv]
  · rw [Complex.cos_arg hz]
    have hnorm : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
    have hne : Real.sqrt (u ^ 2 + v ^ 2) ≠ 0 := by
      rw [← hnorm]; exact norm_ne_zero_iff.mpr hz
    rw [hnorm]; simp [mul_div_cancel₀ _ hne]

private theorem sqrt_mul_sin_arg (u v : ℝ) :
    Real.sqrt (u ^ 2 + v ^ 2) * Real.sin (Complex.arg ((u : ℂ) + (v : ℂ) * Complex.I)) = v := by
  by_cases hz : (u : ℂ) + (v : ℂ) * Complex.I = 0
  · have hu : u = 0 := by simpa using congrArg Complex.re hz
    have hv : v = 0 := by simpa using congrArg Complex.im hz
    simp [hu, hv]
  · rw [Complex.sin_arg]
    have hnorm : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
    have hne : Real.sqrt (u ^ 2 + v ^ 2) ≠ 0 := by
      rw [← hnorm]; exact norm_ne_zero_iff.mpr hz
    rw [hnorm]; simp [mul_div_cancel₀ _ hne]

/-- Tail squared norm `β₀² + ∑_{j ≥ k} β_{2^j}²` for a binary-norm `≤ 1` real state `β`. -/
def fbnTailSq {n : ℕ} (β : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ :=
  (β (zeroBits n)) ^ 2 + ∑ j : Fin n, if k ≤ j.1 then (β (singleBit j)) ^ 2 else 0

/-- Unconditional rotation angles `θ : Fin n → ℝ` for the finite binary norm Ansatz `A_ψ`
(`main.tex:512-520`), avoiding division by `β₀` so it holds for every real unit vector. -/
noncomputable def fbnAngles {n : ℕ} (β : (Fin n → Bool) → ℝ) : Fin n → ℝ := fun k ↦
  if k.1 + 1 < n then
    2 * Complex.arg
      ((Real.sqrt (fbnTailSq β (k.1 + 1)) : ℂ) + (β (singleBit k) : ℂ) * Complex.I)
  else
    2 * Complex.arg ((β (zeroBits n) : ℂ) + (β (singleBit k) : ℂ) * Complex.I)

private theorem fbnTailSq_nonneg {n : ℕ} (β : (Fin n → Bool) → ℝ) (k : ℕ) :
    0 ≤ fbnTailSq β k := by
  unfold fbnTailSq
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)

private theorem fbnTailSq_zero {n : ℕ} (β : (Fin n → Bool) → ℝ)
    (hsupp : ∀ y, 1 < binaryNorm y → β y = 0)
    (hnorm : ∑ y : Fin n → Bool, (β y) ^ 2 = 1) :
    fbnTailSq β 0 = 1 := by
  unfold fbnTailSq
  simp only [Nat.zero_le, ↓reduceIte]
  rw [← hnorm]
  let S : Finset (Fin n → Bool) := insert (zeroBits n) (Finset.univ.image singleBit)
  have hsub : ∑ y : Fin n → Bool, (β y) ^ 2 = ∑ y ∈ S, (β y) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ ?_
    have hgt : 1 < binaryNorm y := by
      by_contra hle
      rcases binaryNorm_le_one_iff.mp (Nat.le_of_not_lt hle) with rfl | ⟨k, rfl⟩
      · exact hy (Finset.mem_insert_self _ _)
      · exact hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    rw [hsupp y hgt]; norm_num
  rw [hsub]
  have hnotmem : zeroBits n ∉ Finset.univ.image (singleBit (n := n)) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    have h0 := congrFun hk k; rw [singleBit_apply, zeroBits_apply] at h0; simp at h0
  rw [Finset.sum_insert hnotmem, Finset.sum_image]
  intro i _ j _ hij
  have h1 := congrFun hij i; rw [singleBit_apply, singleBit_apply] at h1
  simp only [decide_true, true_eq_decide_iff] at h1; exact h1

private theorem fbnTailSq_step {n : ℕ} (β : (Fin n → Bool) → ℝ) {k : ℕ} (hk : k < n) :
    fbnTailSq β k = fbnTailSq β (k + 1) + (β (singleBit ⟨k, hk⟩)) ^ 2 := by
  unfold fbnTailSq
  have hsplit : ∀ j : Fin n,
      (if k ≤ j.1 then (β (singleBit j)) ^ 2 else 0) =
        (if k + 1 ≤ j.1 then (β (singleBit j)) ^ 2 else 0) +
        (if j = ⟨k, hk⟩ then (β (singleBit j)) ^ 2 else 0) := by
    intro j
    by_cases h1 : k + 1 ≤ j.1
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, show k ≤ j.1 by omega, hne]
    · by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp [h1]
      · have hlt : ¬(k ≤ j.1) := fun hle ↦ h2 (Fin.ext (show j.1 = k by omega))
        simp [h1, h2, hlt]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem fbnTailSq_last {n : ℕ} (β : (Fin n → Bool) → ℝ) (hn : 0 < n) :
    fbnTailSq β (n - 1) = (β (zeroBits n)) ^ 2 + (β (singleBit ⟨n - 1, by omega⟩)) ^ 2 := by
  rw [fbnTailSq_step β (by omega)]
  have h0 : fbnTailSq β (n - 1 + 1) = (β (zeroBits n)) ^ 2 := by
    unfold fbnTailSq
    have : ∑ j : Fin n, (if n - 1 + 1 ≤ j.1 then (β (singleBit j)) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by have := j.2; rw [ite_eq_right (by omega)]
    rw [this, add_zero]
  rw [h0]

/-- Shared step-sequence evaluation lemma for both clean and dirty-ancilla binary-norm Ansätze:
any step family implementing `C^{0^k}_{R_y(θ_k)}` on `x` prepares `∑ β_y |y⟩` on `reg`. -/
theorem eval_fbnStepFamily_ket {N n : ℕ} (hn : 1 ≤ n) (β : (Fin n → Bool) → ℝ)
    (hsupp : ∀ y, 1 < binaryNorm y → β y = 0)
    (hnorm : ∑ y : Fin n → Bool, (β y) ^ 2 = 1)
    (reg : Fin n ↪ Fin N) (step : Fin n → Circuit N)
    (x : Fin N → Bool) (hreg : ∀ i : Fin n, x (reg i) = false)
    (hstep_zero : ∀ k : Fin n,
      Circuit.eval (step k) (ket x) = (placeOne (rotY (fbnAngles β k)) (reg k)).eval (ket x))
    (hstep_single : ∀ (k j : Fin n), j.1 < k.1 →
      Circuit.eval (step k) (ket (Function.update x (reg j) true)) =
        ket (Function.update x (reg j) true)) :
    Circuit.eval ((List.finRange n).flatMap step) (ket x) =
      ∑ y : Fin n → Bool, (β y : ℂ) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      Circuit.eval (((List.finRange n).take m).flatMap step) (ket x) =
      (if m < n then (Real.sqrt (fbnTailSq β m) : ℂ) else (β (zeroBits n) : ℂ)) • ket x +
        ∑ j : Fin n, if j.1 < m then
          (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true) else 0 := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, Circuit.eval_nil, show 0 < n by omega,
        ↓reduceIte, fbnTailSq_zero β hsupp hnorm, Real.sqrt_one, Complex.ofReal_one, one_smul,
        Nat.not_lt_zero, Finset.sum_const_zero, add_zero]
    | succ m ih =>
      have htake : (List.finRange n).take (m + 1) =
          (List.finRange n).take m ++ [⟨m, by omega⟩] := by
        have hlen : m < (List.finRange n).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]; simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append, ih (by omega)]
      set k : Fin n := ⟨m, by omega⟩
      rw [ite_eq_left (by omega : m < n), map_add, map_smul, map_sum]
      have hsum_fixed :
          (∑ j : Fin n, Circuit.eval (step k)
            (if j.1 < m then (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true)
              else 0)) =
          ∑ j : Fin n, if j.1 < m then
            (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjm
        · rw [map_smul, hstep_single k j hjm]
        · simp
      rw [hsum_fixed, hstep_zero k, eval_placeRotY_ket, hreg k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hupd_f : Function.update x (reg k) false = x :=
        Function.update_eq_self_iff.mpr (hreg k).symm
      rw [hupd_f, smul_add, smul_smul, smul_smul]
      have hcos_sin :
          (Real.sqrt (fbnTailSq β m) : ℂ) * (Real.cos (fbnAngles β k / 2) : ℂ) =
            (if m + 1 < n then (Real.sqrt (fbnTailSq β (m + 1)) : ℂ) else (β (zeroBits n) : ℂ)) ∧
          (Real.sqrt (fbnTailSq β m) : ℂ) * (Real.sin (fbnAngles β k / 2) : ℂ) =
            (β (singleBit k) : ℂ) := by
        unfold fbnAngles
        by_cases hmn : m + 1 < n
        · rw [ite_eq_left (show k.1 + 1 < n by exact hmn), ite_eq_left hmn,
            mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          have hsq : fbnTailSq β m =
              (Real.sqrt (fbnTailSq β (m + 1))) ^ 2 + (β (singleBit k)) ^ 2 := by
            rw [Real.sq_sqrt (fbnTailSq_nonneg β (m + 1)), fbnTailSq_step β (by omega)]
          rw [hsq]
          constructor <;> (rw [← Complex.ofReal_mul]; congr 1)
          · exact sqrt_mul_cos_arg _ _
          · exact sqrt_mul_sin_arg _ _
        · rw [ite_eq_right (show ¬(k.1 + 1 < n) by exact hmn), ite_eq_right hmn,
            mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          have hm_eq : m = n - 1 := by omega
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hm_eq
          have hsq : fbnTailSq β m = (β (zeroBits n)) ^ 2 + (β (singleBit k)) ^ 2 := by
            rw [hm_eq, hk_eq, fbnTailSq_last β (by omega)]
          rw [hsq]
          constructor <;> (rw [← Complex.ofReal_mul]; congr 1)
          · exact sqrt_mul_cos_arg _ _
          · exact sqrt_mul_sin_arg _ _
      rw [hcos_sin.1, hcos_sin.2, add_assoc]
      congr 1
      have hsplit : ∀ j : Fin n,
          (if j.1 < m + 1 then (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true)
            else 0) =
            (if j = k then (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true) else 0) +
            (if j.1 < m then (β (singleBit j) : ℂ) • ket (Function.update x (reg j) true)
              else 0) := by
        intro j
        by_cases hjm : j.1 < m
        · have hne : j ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega
          simp [hjm, show j.1 < m + 1 by omega, hne]
        · by_cases hjk : j = k
          · subst hjk; simp [k]
          · have hge : ¬(j.1 < m + 1) := fun hlt ↦ hjk (Fin.ext (show j.1 = m by omega))
            simp [hjm, hjk, hge]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  rw [← htake, hprefix n le_rfl]
  simp only [lt_self_iff_false, ↓reduceIte, Fin.is_lt]
  have hx_zero :
      (fun w ↦ if h : ∃ i : Fin n, reg i = w then zeroBits n h.choose else x w) = x := by
    funext w
    by_cases hex : ∃ i : Fin n, reg i = w
    · rw [dite_eq_left hex, zeroBits_apply, ← hex.choose_spec, hreg]
    · rw [dite_eq_right hex]
  have hx_single (j : Fin n) :
      (fun w ↦ if h : ∃ i : Fin n, reg i = w then singleBit j h.choose else x w) =
        Function.update x (reg j) true := by
    funext w
    by_cases hw : w = reg j
    · subst hw
      have hex : ∃ i : Fin n, reg i = reg j := ⟨j, rfl⟩
      rw [dite_eq_left hex, Function.update_self, reg.injective hex.choose_spec, singleBit_apply]
      simp
    · rw [Function.update_of_ne hw]
      by_cases hex : ∃ i : Fin n, reg i = w
      · rw [dite_eq_left hex, singleBit_apply]
        have hne : hex.choose ≠ j := fun h ↦ hw (hex.choose_spec.symm.trans (congrArg reg h))
        rw [decide_eq_false hne, ← hex.choose_spec, hreg]
      · rw [dite_eq_right hex]
  let S : Finset (Fin n → Bool) := insert (zeroBits n) (Finset.univ.image singleBit)
  have hsub :
      (∑ y : Fin n → Bool, (β y : ℂ) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w)) =
      ∑ y ∈ S, (β y : ℂ) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ ?_
    have hgt : 1 < binaryNorm y := by
      by_contra hle
      rcases binaryNorm_le_one_iff.mp (Nat.le_of_not_lt hle) with rfl | ⟨k, rfl⟩
      · exact hy (Finset.mem_insert_self _ _)
      · exact hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    rw [hsupp y hgt, Complex.ofReal_zero, zero_smul]
  rw [hsub]
  have hnotmem : zeroBits n ∉ Finset.univ.image (singleBit (n := n)) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    have h0 := congrFun hk k; rw [singleBit_apply, zeroBits_apply] at h0; simp at h0
  rw [Finset.sum_insert hnotmem, Finset.sum_image, hx_zero]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hx_single j]
  · intro i _ j _ hij
    have h1 := congrFun hij i; rw [singleBit_apply, singleBit_apply] at h1
    simp only [decide_true, true_eq_decide_iff] at h1; exact h1

theorem oneQubitCount_flatMap {N : ℕ} {α : Type*} (l : List α) (f : α → Circuit N) :
    oneQubitCount (l.flatMap f) = (l.map fun a ↦ oneQubitCount (f a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, oneQubitCount_append, ih]

theorem cnotCount_flatMap {N : ℕ} {α : Type*} (l : List α) (f : α → Circuit N) :
    cnotCount (l.flatMap f) = (l.map fun a ↦ cnotCount (f a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, cnotCount_append, ih]

theorem list_sum_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.sum_append, List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

/-! ### Clean-Ancilla Finite Binary Norm Ansatz `A_ψ` (`main.tex:499-522`) -/

private noncomputable def fbnCleanStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (k : Fin n) : Circuit N :=
  if h0 : k.1 = 0 then
    [placeOne (rotY (θ k)) (reg k)]
  else if h1 : k.1 = 1 then
    ctrlRotYCircuit false (θ k) (reg ⟨0, by omega⟩) (reg k)
      (fun h ↦ by have hv := congrArg Fin.val (reg.injective h); dsimp only at hv; omega)
  else
    let ctrls := waPrefixEmb reg k.1 (by have := k.2; omega)
    let ancsK := waPrefixEmb ancs (k.1 - 1) (by have := k.2; omega)
    let fwd := andLadderClean (by omega : 2 ≤ k.1) (fun _ ↦ false) ctrls ancsK
      (waDisj_prefix hdisj _ _)
    let mid := ctrlRotYCircuit true (θ k) (ancsK ⟨k.1 - 2, by omega⟩) (reg k)
      (fun h ↦ hdisj k ⟨k.1 - 2, by omega⟩ h.symm)
    fwd ++ mid ++ adjointCircuit fwd

/-- Clean-ancilla finite binary norm Ansatz `A_ψ` (`main.tex:499-522`, Fig. 4) on `n ≥ 2` qubits:
uses EXACTLY `8n² + 15 - 22n` single-qubit gates, `6n² + 10 - 16n` CNOTs, and `n - 2` strict pure
ancillas. -/
noncomputable def fbnCleanCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    Circuit N :=
  (List.finRange n).flatMap (fbnCleanStep hn θ reg ancs hdisj)

private theorem isOver_elementary_fbnCleanStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (k : Fin n) :
    (fbnCleanStep hn θ reg ancs hdisj k).IsOver elementaryGateSet := by
  unfold fbnCleanStep
  split_ifs
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _
  · exact isOver_elementary_ctrlRotYCircuit _ _ _ _ _
  · have hfwd := isOver_elementary_andLadderClean (by omega : 2 ≤ k.1) (fun _ ↦ false)
      (waPrefixEmb reg k.1 (by have := k.2; omega))
      (waPrefixEmb ancs (k.1 - 1) (by have := k.2; omega))
      (waDisj_prefix hdisj _ _)
    exact isOver_append (isOver_append hfwd (isOver_elementary_ctrlRotYCircuit _ _ _ _ _))
      (isOver_elementary_adjointCircuit hfwd)

theorem isOver_elementary_fbnCleanCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    (fbnCleanCircuit hn θ reg ancs hdisj).IsOver elementaryGateSet := by
  unfold fbnCleanCircuit
  intro g hg; rw [List.mem_flatMap] at hg
  rcases hg with ⟨k, _, hgk⟩
  exact isOver_elementary_fbnCleanStep hn θ reg ancs hdisj k g hgk

private theorem oneQubitCount_fbnCleanStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (k : Fin n) :
    oneQubitCount (fbnCleanStep hn θ reg ancs hdisj k) =
      if k.1 = 0 then 1 else if k.1 = 1 then 2 else 16 * k.1 - 14 := by
  unfold fbnCleanStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0, ite_eq_left h0]; simp
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1, ite_eq_left h1]; exact oneQubitCount_ctrlRotYCircuit _ _ _ _ _
    · rw [dite_eq_right h1, ite_eq_right h1]
      rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_adjointCircuit,
        oneQubitCount_andLadderClean, oneQubitCount_ctrlRotYCircuit]
      omega

private theorem cnotCount_fbnCleanStep {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (k : Fin n) :
    cnotCount (fbnCleanStep hn θ reg ancs hdisj k) =
      if k.1 = 0 then 0 else if k.1 = 1 then 2 else 12 * k.1 - 10 := by
  unfold fbnCleanStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0, ite_eq_left h0]; simp
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1, ite_eq_left h1]; exact cnotCount_ctrlRotYCircuit _ _ _ _ _
    · rw [dite_eq_right h1, ite_eq_right h1]
      rw [cnotCount_append, cnotCount_append, cnotCount_adjointCircuit,
        cnotCount_andLadderClean, cnotCount_ctrlRotYCircuit]
      omega

theorem oneQubitCount_fbnCleanCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    oneQubitCount (fbnCleanCircuit hn θ reg ancs hdisj) = 8 * n ^ 2 + 15 - 22 * n := by
  unfold fbnCleanCircuit
  rw [oneQubitCount_flatMap, list_sum_finRange]
  simp_rw [oneQubitCount_fbnCleanStep]
  have hsum : ∀ m : ℕ, 2 ≤ m →
      (∑ k : Fin m, if k.1 = 0 then 1 else if k.1 = 1 then 2 else 16 * k.1 - 14) =
        8 * m ^ 2 + 15 - 22 * m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1; decide
      · rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have h22 : 22 * m ≤ 8 * m ^ 2 + 15 := by nlinarith
        have h22' : 22 * (m + 1) ≤ 8 * (m + 1) ^ 2 + 15 := by nlinarith
        omega
  exact hsum n hn

theorem cnotCount_fbnCleanCircuit {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j) :
    cnotCount (fbnCleanCircuit hn θ reg ancs hdisj) = 6 * n ^ 2 + 10 - 16 * n := by
  unfold fbnCleanCircuit
  rw [cnotCount_flatMap, list_sum_finRange]
  simp_rw [cnotCount_fbnCleanStep]
  have hsum : ∀ m : ℕ, 2 ≤ m →
      (∑ k : Fin m, if k.1 = 0 then 0 else if k.1 = 1 then 2 else 12 * k.1 - 10) =
        6 * m ^ 2 + 10 - 16 * m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1; decide
      · rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have h16 : 16 * m ≤ 6 * m ^ 2 + 10 := by nlinarith
        have h16' : 16 * (m + 1) ≤ 6 * (m + 1) ^ 2 + 10 := by nlinarith
        omega
  exact hsum n hn

private theorem eval_fbnCleanStep_ket {N n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (k : Fin n) (x : Fin N → Bool) (hanc : ∀ j : Fin (n - 2), x (ancs j) = false) :
    Circuit.eval (fbnCleanStep hn θ reg ancs hdisj k) (ket x) =
      if ∀ i : Fin n, i.1 < k.1 → x (reg i) = false then
        (placeOne (rotY (θ k)) (reg k)).eval (ket x)
      else ket x := by
  unfold fbnCleanStep
  by_cases h0 : k.1 = 0
  · rw [dite_eq_left h0]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [ite_eq_left (fun i hi ↦ by omega)]
  · rw [dite_eq_right h0]
    by_cases h1 : k.1 = 1
    · rw [dite_eq_left h1, eval_ctrlRotYCircuit_ket]
      have hiff : (x (reg ⟨0, by omega⟩) = false) ↔
          ∀ i : Fin n, i.1 < k.1 → x (reg i) = false := by
        constructor
        · intro hx i hi
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0]; exact hx
        · intro h; exact h ⟨0, by omega⟩ (by dsimp only; omega)
      by_cases hc : x (reg ⟨0, by omega⟩) = false
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
    · rw [dite_eq_right h1]
      set ctrls := waPrefixEmb reg k.1 (by have := k.2; omega)
      set ancsK := waPrefixEmb ancs (k.1 - 1) (by have := k.2; omega)
      have hancK : ∀ j : Fin (k.1 - 1), x (ancsK j) = false := fun j ↦ hanc ⟨j.1, by omega⟩
      rw [Circuit.eval_append, Circuit.eval_append,
        eval_andLadderClean_ket (by omega) (fun _ ↦ false) ctrls ancsK
          (waDisj_prefix hdisj _ _) x hancK,
        eval_ctrlRotYCircuit_ket]
      set z1 : Fin N → Bool := fun w ↦
        if h : ∃ j : Fin (k.1 - 1), ancsK j = w then
          prefixMatch (fun _ ↦ false) ctrls (h.choose.1 + 1) x else x w
      have hex_top : ∃ j : Fin (k.1 - 1), ancsK j = ancsK ⟨k.1 - 2, by omega⟩ :=
        ⟨⟨k.1 - 2, by omega⟩, rfl⟩
      have hch_top : hex_top.choose = ⟨k.1 - 2, by omega⟩ := ancsK.injective hex_top.choose_spec
      have hz1_top :
          (if h : ∃ j : Fin (k.1 - 1), ancsK j = ancsK ⟨k.1 - 2, by omega⟩ then
            prefixMatch (fun _ ↦ false) ctrls (h.choose.1 + 1) x
          else x (ancsK ⟨k.1 - 2, by omega⟩)) =
          decide (∀ i : Fin n, i.1 < k.1 → x (reg i) = false) := by
        rw [dite_eq_left hex_top, hch_top]
        refine Bool.eq_iff_iff.mpr ?_
        rw [prefixMatch_eq_true_iff, decide_eq_true_eq]
        refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
        · exact h ⟨i.1, hi⟩ (by dsimp only; omega)
        · exact h ⟨i.1, by have := i.2; have := k.2; omega⟩ (by have := i.2; omega)
      rw [hz1_top]
      by_cases hall : ∀ i : Fin n, i.1 < k.1 → x (reg i) = false
      · rw [decide_eq_true hall, ite_eq_left rfl, ite_eq_left hall,
          eval_placeRotY_ket, eval_placeRotY_ket, map_add, map_smul, map_smul]
        have hnot_rk : ¬∃ j : Fin (k.1 - 1), ancsK j = reg k :=
          fun ⟨j, hj⟩ ↦ hdisj k ⟨j.1, by omega⟩ hj.symm
        have hz1_rk : z1 (reg k) = x (reg k) := by dsimp only [z1]; rw [dite_eq_right hnot_rk]
        rw [hz1_rk]
        have hupd_eq (b : Bool) :
            Function.update z1 (reg k) b =
              fun w ↦ if h : ∃ j : Fin (k.1 - 1), ancsK j = w then
                prefixMatch (fun _ ↦ false) ctrls (h.choose.1 + 1) (Function.update x (reg k) b)
              else Function.update x (reg k) b w := by
          funext w
          by_cases hwk : w = reg k
          · subst hwk; rw [Function.update_self, Function.update_self, dite_eq_right hnot_rk]
          · rw [Function.update_of_ne hwk]
            by_cases hex : ∃ j : Fin (k.1 - 1), ancsK j = w
            · dsimp only [z1]; rw [dite_eq_left hex, dite_eq_left hex]
              have hne : ∀ i : Fin k.1, ctrls i ≠ reg k := fun i h ↦ by
                dsimp only [ctrls] at h; rw [waPrefixEmb_apply] at h
                have hv := congrArg Fin.val (reg.injective h)
                dsimp only at hv; have := i.2; omega
              rw [prefixMatch_update_outside _ ctrls _ (reg k) hne]
            · dsimp only [z1]; rw [dite_eq_right hex, dite_eq_right hex, Function.update_of_ne hwk]
        have hanc_upd (b : Bool) :
            ∀ j : Fin (k.1 - 1), Function.update x (reg k) b (ancsK j) = false := fun j ↦ by
          rw [Function.update_of_ne (fun h ↦ hdisj k ⟨j.1, by omega⟩ h.symm)]; exact hancK j
        rw [hupd_eq false, hupd_eq true,
          ← eval_andLadderClean_ket (by omega) (fun _ ↦ false) ctrls ancsK
            (waDisj_prefix hdisj _ _) _ (hanc_upd false),
          ← eval_andLadderClean_ket (by omega) (fun _ ↦ false) ctrls ancsK
            (waDisj_prefix hdisj _ _) _ (hanc_upd true),
          eval_adjointCircuit_eval, eval_adjointCircuit_eval]
      · rw [decide_eq_false hall, ite_eq_right Bool.false_ne_true, ite_eq_right hall,
          ← eval_andLadderClean_ket (by omega) (fun _ ↦ false) ctrls ancsK
            (waDisj_prefix hdisj _ _) x hancK,
          eval_adjointCircuit_eval]

theorem eval_fbnCleanCircuit_ket {N n : ℕ} (hn : 2 ≤ n) (β : (Fin n → Bool) → ℝ)
    (hsupp : ∀ y, 1 < binaryNorm y → β y = 0)
    (hnorm : ∑ y : Fin n → Bool, (β y) ^ 2 = 1)
    (reg : Fin n ↪ Fin N) (ancs : Fin (n - 2) ↪ Fin N) (hdisj : ∀ i j, reg i ≠ ancs j)
    (x : Fin N → Bool) (hreg : ∀ i : Fin n, x (reg i) = false)
    (hanc : ∀ j : Fin (n - 2), x (ancs j) = false) :
    Circuit.eval (fbnCleanCircuit hn (fbnAngles β) reg ancs hdisj) (ket x) =
      ∑ y : Fin n → Bool, (β y : ℂ) •
        ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else x w) := by
  refine eval_fbnStepFamily_ket (by omega) β hsupp hnorm reg
    (fbnCleanStep hn (fbnAngles β) reg ancs hdisj) x hreg ?_ ?_
  · intro k
    rw [eval_fbnCleanStep_ket hn _ reg ancs hdisj k x hanc, ite_eq_left (fun i _ ↦ hreg i)]
  · intro k j hjk
    rw [eval_fbnCleanStep_ket hn _ reg ancs hdisj k]
    · have hnot : ¬∀ i : Fin n, i.1 < k.1 → Function.update x (reg j) true (reg i) = false := by
        intro h; have hj := h j hjk; simp at hj
      rw [ite_eq_right hnot]
    · intro a; rw [Function.update_of_ne (fun h ↦ hdisj j a h.symm)]; exact hanc a

/-- Theorem (`theorem Finite binary norm Ansatz`, `main.tex:499-522`):
for `n ≥ 2` and any real unit state `|ψ⟩ = ∑_{|i|_b ≤ 1} β_i |i⟩`, there is an explicit elementary
circuit `A_ψ` with `n - 2` strict pure ancillas (`HasPureAncilla`), EXACTLY `8n² + 15 - 22n`
single-qubit gates, and `6n² + 10 - 16n ≤ 6n² + 10 - 6n` CNOTs preparing `|ψ⟩` from `|0⟩^n`. -/
theorem finiteBinaryNorm_statePrep {n : ℕ} (hn : 2 ≤ n) (β : (Fin n → Bool) → ℝ)
    (hsupp : ∀ y, 1 < binaryNorm y → β y = 0)
    (hnorm : ∑ y : Fin n → Bool, (β y) ^ 2 = 1) :
    ∃ C : Circuit ((n - 2) + n),
      C.IsOver elementaryGateSet ∧
      oneQubitCount C = 8 * n ^ 2 + 15 - 22 * n ∧
      cnotCount C ≤ 6 * n ^ 2 + 10 - 6 * n ∧
      HasPureAncilla (n - 2) n (Circuit.matrix C) ∧
      Circuit.eval C (tensorState (ketZero (n - 2)) (ketZero n)) =
        tensorState (ketZero (n - 2)) (WithLp.toLp 2 fun y ↦ (β y : ℂ)) := by
  let ancs : Fin (n - 2) ↪ Fin ((n - 2) + n) := waShiftEmb 0 (by omega)
  let reg : Fin n ↪ Fin ((n - 2) + n) := waShiftEmb (n - 2) (by omega)
  let hdisj : ∀ i j, reg i ≠ ancs j := fun i j h ↦ by
    have hv := congrArg Fin.val h; have := j.2
    dsimp only [reg, ancs] at hv
    rw [waShiftEmb_apply, waShiftEmb_apply] at hv; dsimp only at hv; omega
  let C := fbnCleanCircuit hn (fbnAngles β) reg ancs hdisj
  refine ⟨C, isOver_elementary_fbnCleanCircuit hn _ reg ancs hdisj,
    oneQubitCount_fbnCleanCircuit hn _ reg ancs hdisj, ?_, ?_, ?_⟩
  · rw [cnotCount_fbnCleanCircuit]; omega
  · have hstep_pure : ∀ (k : Fin n) (y : Fin n → Bool),
        ∃ φ : Qubits n,
          Circuit.eval (fbnCleanStep hn (fbnAngles β) reg ancs hdisj k)
            (tensorState (ketZero (n - 2)) (ket y)) =
          tensorState (ketZero (n - 2)) φ := by
      intro k y
      rw [ketZero_eq, tensorState_ket, eval_fbnCleanStep_ket]
      · split_ifs
        · rw [eval_placeRotY_ket]
          have hupd (b : Bool) :
              Function.update (joinBits (zeroBits (n - 2)) y) (reg k) b =
                joinBits (zeroBits (n - 2)) (Function.update y k b) := by
            funext w
            refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) w
            · have hne : Fin.castAdd n a ≠ reg k := fun h ↦ by
                have hv := congrArg Fin.val h; have := a.2
                dsimp only [reg] at hv; rw [waShiftEmb_apply] at hv
                simp only [Fin.val_castAdd] at hv; omega
              rw [Function.update_of_ne hne]; simp
            · have hidx : Fin.natAdd (n - 2) i = reg i :=
                Fin.ext (by dsimp only [reg]; rw [waShiftEmb_apply]; simp)
              rw [hidx]
              by_cases hik : i = k
              · subst hik; simp [← hidx]
              · have hne : reg i ≠ reg k := fun h ↦ hik (reg.injective h)
                rw [Function.update_of_ne hne, ← hidx]
                simp [Function.update_of_ne hik]
          rw [hupd false, hupd true, ← tensorState_ket, ← tensorState_ket,
            ← tensorState_smul_right, ← tensorState_smul_right, ← tensorState_add_right]
          exact ⟨_, rfl⟩
        · exact ⟨ket y, (tensorState_ket _ _).symm⟩
      · intro j
        have hidx : ancs j = Fin.castAdd n j :=
          Fin.ext (by dsimp only [ancs]; rw [waShiftEmb_apply]; simp)
        rw [hidx]; simp [zeroBits_apply]
    have hlist_pure : ∀ (l : List (Fin n)) (φ : Qubits n),
        ∃ φ' : Qubits n,
          Circuit.eval (l.flatMap (fbnCleanStep hn (fbnAngles β) reg ancs hdisj))
            (tensorState (ketZero (n - 2)) φ) =
          tensorState (ketZero (n - 2)) φ' := by
      intro l
      induction l with
      | nil => intro φ; exact ⟨φ, by simp⟩
      | cons k t iht =>
        intro φ
        rw [List.flatMap_cons, Circuit.eval_append]
        have hdecomp : φ = ∑ y : Fin n → Bool, φ.ofLp y • ket y := by
          ext z; simp [WithLp.ofLp_sum, ket_apply]
        have h1 : ∃ φ₁ : Qubits n,
            Circuit.eval (fbnCleanStep hn (fbnAngles β) reg ancs hdisj k)
              (tensorState (ketZero (n - 2)) φ) =
            tensorState (ketZero (n - 2)) φ₁ := by
          choose f hf using hstep_pure k
          refine ⟨∑ y : Fin n → Bool, φ.ofLp y • f y, ?_⟩
          conv_lhs => rw [hdecomp]
          rw [tensorState_sum_right, map_sum, tensorState_sum_right]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [tensorState_smul_right, map_smul, hf y, tensorState_smul_right]
        rcases h1 with ⟨φ₁, hφ₁⟩
        rw [hφ₁]
        exact iht φ₁
    rw [hasPureAncilla_iff]
    intro ψ
    exact hlist_pure (List.finRange n) ψ
  · rw [ketZero_eq, ketZero_eq, tensorState_ket,
      eval_fbnCleanCircuit_ket hn β hsupp hnorm reg ancs hdisj]
    · have hket_eq (y : Fin n → Bool) :
          ket (fun w ↦ if h : ∃ i : Fin n, reg i = w then y h.choose else
            joinBits (zeroBits (n - 2)) (zeroBits n) w) =
          tensorState (ket (zeroBits (n - 2))) (ket y) := by
        rw [tensorState_ket]; congr 1; funext w
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) w
        · have hno : ¬∃ i : Fin n, reg i = Fin.castAdd n a := by
            rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; have := a.2
            dsimp only [reg] at hv; rw [waShiftEmb_apply] at hv
            simp only [Fin.val_castAdd] at hv; omega
          rw [dite_eq_right hno]; simp
        · have hidx : reg i = Fin.natAdd (n - 2) i :=
            Fin.ext (by dsimp only [reg]; rw [waShiftEmb_apply]; simp)
          have hex : ∃ j : Fin n, reg j = Fin.natAdd (n - 2) i := ⟨i, hidx⟩
          rw [dite_eq_left hex, reg.injective (hex.choose_spec.trans hidx.symm)]
          simp
      simp_rw [hket_eq, ← tensorState_smul_right, ← tensorState_sum_right]
      congr 1; ext z; simp [WithLp.ofLp_sum, ket_apply]
    · intro i
      have hidx : reg i = Fin.natAdd (n - 2) i :=
        Fin.ext (by dsimp only [reg]; rw [waShiftEmb_apply]; simp)
      rw [hidx]; simp [zeroBits_apply]
    · intro j
      have hidx : ancs j = Fin.castAdd n j :=
        Fin.ext (by dsimp only [ancs]; rw [waShiftEmb_apply]; simp)
      rw [hidx]; simp [zeroBits_apply]

end Papers.arxiv_2411_01131
