module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22157.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQueryUpdate
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unruh's Reprogrammable Quantum Random Oracle Lemma (Lemma 13)

Formalizes Lemma 13 (`\label{unr14:reprogrammable}`, Unruh 2014 Lemma 3, `main.tex:583-591`) of
arXiv:2410.22157 unconditionally under standard Lean axioms, together with the sharp Born-rule
projector overlap bound and tensor-isometry primitives reused in `RandomOracleQPV`:

- `abs_re_trace_orthProj_pureState_sub_le`: sharp overlap bound
  `|Re Tr[P |a⟩⟨a|] - Re Tr[P |b⟩⟨b|]| ≤ ‖a - b‖` for arbitrary orthogonal projectors `P`.
- `reindexIsometry`, `tensorRightIsometry`, `tensorLeftIsometry`, `tensor_isometry_comm`,
  `runValueIso`: composable linear-isometry primitives for multi-register QROM adversaries.
- `unruh_reprogrammable_oracle` & `unruh_reprogrammable_oracle_bitstring`:
  `|P_A^1 - P_A^2| ≤ 2 * q * √(P_C)` proved via `Cslib.Quantum.norm_runValue_update_sub_le`
  and `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib Cslib.Quantum
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Sharp overlap bound for orthogonal projectors and tensor-isometry primitives -/

/-- **Sharp Born-rule overlap bound for arbitrary orthogonal projectors**:
if `P : Matrix κ κ ℂ` is an orthogonal projector and `a, b : EuclideanSpace ℂ κ` are unit vectors,
then `|Re Tr[P |a⟩⟨a|] - Re Tr[P |b⟩⟨b|]| ≤ ‖a - b‖`. -/
theorem abs_re_trace_orthProj_pureState_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} (hP : IsOrthProj P)
    {a b : EuclideanSpace ℂ κ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |(P * pureState a).trace.re - (P * pureState b).trace.re| ≤ ‖a - b‖ := by
  classical
  let e := hP.isHermitian.eigenvectorBasis
  let lam := hP.isHermitian.eigenvalues
  have hev_lin : ∀ i : κ, P.toEuclideanLin (e i) = (lam i : ℂ) • (e i) := fun i => by
    ext j
    change (P *ᵥ (e i).ofLp) j = ((lam i : ℂ) • (e i)).ofLp j
    simpa using congrFun (hP.isHermitian.mulVec_eigenvectorBasis i) j
  have hlam01 : ∀ i : κ, lam i = 0 ∨ lam i = 1 := by
    intro i
    have hsq_vec : P.toEuclideanLin (P.toEuclideanLin (e i)) = P.toEuclideanLin (e i) := by
      rw [← toEuclideanLin_mul, hP.mul_self]
    rw [hev_lin i, map_smul, hev_lin i, smul_smul] at hsq_vec
    have hinner := congrArg (inner ℂ (e i)) hsq_vec
    simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i,
      RCLike.ofReal_one, one_pow, mul_one] at hinner
    have hre : lam i * lam i = lam i := by exact_mod_cast hinner
    have hfac : lam i * (lam i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S : Finset κ := Finset.univ.filter fun i : κ => lam i = 1
  have hmeas : ∀ v : EuclideanSpace ℂ κ,
      (P * pureState v).trace.re = measureProb (e.repr v) S := by
    intro v
    rw [trace_mul_pureState]
    have hrepr : v = ∑ i : κ, (e.repr v).ofLp i • e i := (e.sum_repr v).symm
    have hPv : P.toEuclideanLin v = ∑ i : κ, ((e.repr v).ofLp i * (lam i : ℂ)) • e i := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hev_lin i, smul_smul, mul_comm]
    have hinner : inner ℂ v (P.toEuclideanLin v) =
        ∑ i : κ, ((lam i : ℝ) : ℂ) * ((‖(e.repr v).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ v (P.toEuclideanLin v) =
          inner ℂ (∑ i : κ, (e.repr v).ofLp i • e i)
            (∑ j : κ, ((e.repr v).ofLp j * (lam j : ℂ)) • e j) := by
        rw [hPv]
        exact congrArg (fun u => inner ℂ u _) hrepr
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
        have hsq : star ((e.repr v).ofLp i) * (e.repr v).ofLp i =
            ((‖(e.repr v).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [RCLike.ofReal_one, one_pow, mul_one, ← Complex.star_def]
        calc
          star ((e.repr v).ofLp i) * ((e.repr v).ofLp i * (lam i : ℂ))
              = (lam i : ℂ) * (star ((e.repr v).ofLp i) * (e.repr v).ofLp i) := by ring
          _ = ((lam i : ℝ) : ℂ) * ((‖(e.repr v).ofLp i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hji)]
        simp
      · simp
    rw [hinner, Complex.re_sum, measureProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rcases hlam01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hmeas a, hmeas b]
  have hna : ‖e.repr a‖ = 1 := by rw [e.repr.norm_map, ha]
  have hnb : ‖e.repr b‖ = 1 := by rw [e.repr.norm_map, hb]
  have hle := abs_measureProb_sub_le_norm_sub hna hnb S
  rwa [← map_sub, e.repr.norm_map] at hle

/-- Reindexing `EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ B` induced by `e : A ≃ B`. -/
noncomputable def reindexIsometry {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) :
    EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun ψ := WithLp.toLp 2 fun b => ψ.ofLp (e.symm b)
  invFun φ := WithLp.toLp 2 fun a => φ.ofLp (e a)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  left_inv ψ := by ext a; simp
  right_inv φ := by ext b; simp
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun b => ψ.ofLp (e.symm b) : EuclideanSpace ℂ B)‖ = ‖ψ‖
    have hsq : ‖(WithLp.toLp 2 fun b => ψ.ofLp (e.symm b) : EuclideanSpace ℂ B)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 fun b => ψ.ofLp (e.symm b) : EuclideanSpace ℂ B),
      norm_nonneg ψ]

theorem reindexIsometry_apply {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (ψ : EuclideanSpace ℂ A) (b : B) :
    (reindexIsometry e ψ).ofLp b = ψ.ofLp (e.symm b) := by rfl

/-- Tensoring a linear isometry `f : A →ₗᵢ B` on the right of a spectator space `C`:
`(I_C ⊗ f) : EuclideanSpace ℂ (C × A) →ₗᵢ[ℂ] EuclideanSpace ℂ (C × B)`. -/
noncomputable def tensorRightIsometry (C : Type*) [Fintype C] {A B : Type*} [Fintype A] [Fintype B]
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (C × A) →ₗᵢ[ℂ] EuclideanSpace ℂ (C × B) where
  toFun ψ := WithLp.toLp 2 fun cb => (f (WithLp.toLp 2 fun a => ψ.ofLp (cb.1, a))).ofLp cb.2
  map_add' ψ₁ ψ₂ := by
    ext ⟨c, b⟩
    have hslice : (WithLp.toLp 2 fun a => (ψ₁ + ψ₂).ofLp (c, a) : EuclideanSpace ℂ A) =
        (WithLp.toLp 2 fun a => ψ₁.ofLp (c, a)) + (WithLp.toLp 2 fun a => ψ₂.ofLp (c, a)) := by
      ext a; rfl
    change (f _).ofLp b = (f _).ofLp b + (f _).ofLp b
    rw [hslice, map_add]; rfl
  map_smul' z ψ := by
    ext ⟨c, b⟩
    have hslice : (WithLp.toLp 2 fun a => (z • ψ).ofLp (c, a) : EuclideanSpace ℂ A) =
        z • (WithLp.toLp 2 fun a => ψ.ofLp (c, a)) := by
      ext a; rfl
    change (f _).ofLp b = z * (f _).ofLp b
    rw [hslice, map_smul]; rfl
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun cb : C × B =>
        (f (WithLp.toLp 2 fun a => ψ.ofLp (cb.1, a))).ofLp cb.2 : EuclideanSpace ℂ (C × B))‖ = ‖ψ‖
    have hsq :
        ‖(WithLp.toLp 2 fun cb : C × B =>
          (f (WithLp.toLp 2 fun a => ψ.ofLp (cb.1, a))).ofLp cb.2 : EuclideanSpace ℂ (C × B))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hf := f.norm_map (WithLp.toLp 2 fun a => ψ.ofLp (c, a))
      have hfsq : ‖f (WithLp.toLp 2 fun a => ψ.ofLp (c, a))‖ ^ 2 =
          ‖(WithLp.toLp 2 fun a => ψ.ofLp (c, a) : EuclideanSpace ℂ A)‖ ^ 2 := by rw [hf]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hfsq
      exact hfsq
    nlinarith [norm_nonneg (WithLp.toLp 2 fun cb : C × B =>
        (f (WithLp.toLp 2 fun a => ψ.ofLp (cb.1, a))).ofLp cb.2 : EuclideanSpace ℂ (C × B)),
      norm_nonneg ψ]

theorem tensorRightIsometry_apply (C : Type*) [Fintype C] {A B : Type*} [Fintype A] [Fintype B]
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ (C × A)) (c : C) (b : B) :
    (tensorRightIsometry C f ψ).ofLp (c, b) =
      (f (WithLp.toLp 2 fun a => ψ.ofLp (c, a))).ofLp b := by rfl

theorem tensorRightIsometry_comp (C : Type*) [Fintype C] {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D]
    (g : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ D)
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ (C × A)) :
    tensorRightIsometry C (g.comp f) ψ =
      tensorRightIsometry C g (tensorRightIsometry C f ψ) := by
  ext ⟨c, d⟩
  rfl

theorem tensorRightIsometry_comp_eq (C : Type*) [Fintype C] {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D]
    (g : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ D)
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    (tensorRightIsometry C g).comp (tensorRightIsometry C f) =
      tensorRightIsometry C (g.comp f) := by
  apply LinearIsometry.ext
  intro ψ
  ext ⟨c, d⟩
  rfl

/-- Tensoring a linear isometry `f : A →ₗᵢ B` on the left of a spectator space `C`:
`(f ⊗ I_C) : EuclideanSpace ℂ (A × C) →ₗᵢ[ℂ] EuclideanSpace ℂ (B × C)`. -/
noncomputable def tensorLeftIsometry (C : Type*) [Fintype C] {A B : Type*} [Fintype A] [Fintype B]
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (A × C) →ₗᵢ[ℂ] EuclideanSpace ℂ (B × C) :=
  (reindexIsometry (Equiv.prodComm C B)).toLinearIsometry.comp
    ((tensorRightIsometry C f).comp (reindexIsometry (Equiv.prodComm A C)).toLinearIsometry)

theorem tensorLeftIsometry_apply (C : Type*) [Fintype C] {A B : Type*} [Fintype A] [Fintype B]
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ (A × C)) (b : B) (c : C) :
    (tensorLeftIsometry C f ψ).ofLp (b, c) =
      (f (WithLp.toLp 2 fun a => ψ.ofLp (a, c))).ofLp b := by
  rfl

theorem tensorLeftIsometry_comp (C : Type*) [Fintype C] {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D]
    (g : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ D)
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ (A × C)) :
    tensorLeftIsometry C (g.comp f) ψ =
      tensorLeftIsometry C g (tensorLeftIsometry C f ψ) := by
  ext ⟨d, c⟩
  rfl

theorem tensorLeftIsometry_comp_eq (C : Type*) [Fintype C] {A B D : Type*}
    [Fintype A] [Fintype B] [Fintype D]
    (g : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ D)
    (f : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    (tensorLeftIsometry C g).comp (tensorLeftIsometry C f) =
      tensorLeftIsometry C (g.comp f) := by
  apply LinearIsometry.ext
  intro ψ
  ext ⟨d, c⟩
  rfl

theorem linearIsometry_ofLp_eq_sum_ket {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X]
    (h : EuclideanSpace ℂ X →ₗᵢ[ℂ] EuclideanSpace ℂ Y)
    (v : EuclideanSpace ℂ X) (y : Y) :
    (h v).ofLp y = ∑ x : X, v.ofLp x * (h (ket x)).ofLp y := by
  have hv : v = ∑ x : X, v.ofLp x • ket x := by
    ext x'
    simp [ket_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  have hsum_ofLp : ∀ (s : Finset X) (F : X → EuclideanSpace ℂ Y),
      (∑ x ∈ s, F x).ofLp y = ∑ x ∈ s, (F x).ofLp y := by
    intro s F
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_ofLp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]; rfl

/-- Commutativity of disjoint tensor isometries `(I_{B₁} ⊗ g) ∘ (f ⊗ I_{A₂}) =
(f ⊗ I_{B₂}) ∘ (I_{A₁} ⊗ g)`. -/
theorem tensor_isometry_comm {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    (f : EuclideanSpace ℂ A₁ →ₗᵢ[ℂ] EuclideanSpace ℂ B₁)
    (g : EuclideanSpace ℂ A₂ →ₗᵢ[ℂ] EuclideanSpace ℂ B₂)
    (ψ : EuclideanSpace ℂ (A₁ × A₂)) :
    tensorRightIsometry B₁ g (tensorLeftIsometry A₂ f ψ) =
      tensorLeftIsometry B₂ f (tensorRightIsometry A₁ g ψ) := by
  classical
  ext ⟨b₁, b₂⟩
  rw [tensorRightIsometry_apply, tensorLeftIsometry_apply,
    linearIsometry_ofLp_eq_sum_ket g, linearIsometry_ofLp_eq_sum_ket f]
  have hL :
      (∑ a₂ : A₂, (tensorLeftIsometry A₂ f ψ).ofLp (b₁, a₂) * (g (ket a₂)).ofLp b₂) =
      ∑ a₂ : A₂, ∑ a₁ : A₁, ψ.ofLp (a₁, a₂) * (f (ket a₁)).ofLp b₁ * (g (ket a₂)).ofLp b₂ := by
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [tensorLeftIsometry_apply, linearIsometry_ofLp_eq_sum_ket f, Finset.sum_mul]
  have hR :
      (∑ a₁ : A₁, (tensorRightIsometry A₁ g ψ).ofLp (a₁, b₂) * (f (ket a₁)).ofLp b₁) =
      ∑ a₁ : A₁, ∑ a₂ : A₂, ψ.ofLp (a₁, a₂) * (g (ket a₂)).ofLp b₂ * (f (ket a₁)).ofLp b₁ := by
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [tensorRightIsometry_apply, linearIsometry_ofLp_eq_sum_ket g, Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring

/-- `LinearIsometry` version of `Cslib.Quantum.runValue` for composing oracle query rounds. -/
noncomputable def runValueIso {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α) :
    ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W
  | 0 => U 0
  | t + 1 => (U (t + 1)).comp ((valueOracle step H).toLinearIsometry.comp (runValueIso step U H t))

theorem runValueIso_zero {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α) :
    runValueIso step U H 0 = U 0 := by
  rfl

theorem runValueIso_succ {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α) (t : ℕ) :
    runValueIso step U H (t + 1) =
      (U (t + 1)).comp ((valueOracle step H).toLinearIsometry.comp (runValueIso step U H t)) := by
  rfl

theorem runValueIso_apply {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α)
    (ψ : ValueState ι V W) (t : ℕ) :
    runValueIso step U H t ψ = runValue step U ψ H t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runValueIso_succ, runValue]
    change U (t + 1) (valueOracle step H (runValueIso step U H t ψ)) = _
    rw [ih]

/-! ### Lemma 13: Unruh's reprogrammable random-oracle lemma -/

/-- Acceptance probability `P_A^1` in the real (unreprogrammed) game of Lemma 13
(`main.tex:586`). -/
noncomputable def reprogProbReal {ι V W α κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Fintype κ]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q₁ : ℕ)
    (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (post : (ι → α) → ι → α → ValueState ι V W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (ι → α) → ι → α → Matrix κ κ ℂ) : ℝ :=
  𝔼 H : ι → α, 𝔼 r : ι,
    (acceptProj H r (H r) *
      pureState (post H r (H r) (runValue step (U r) (ψ₀ r) H q₁))).trace.re

theorem reprogProbReal_eq {ι V W α κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Fintype κ]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q₁ : ℕ) (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (post : (ι → α) → ι → α → ValueState ι V W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (ι → α) → ι → α → Matrix κ κ ℂ) :
    reprogProbReal step q₁ ψ₀ U post acceptProj =
      𝔼 H : ι → α, 𝔼 r : ι,
        (acceptProj H r (H r) *
          pureState (post H r (H r) (runValue step (U r) (ψ₀ r) H q₁))).trace.re := by
  rfl

/-- Acceptance probability `P_A^2` in the reprogrammed game of Lemma 13 (`main.tex:587`), where
`H` is reprogrammed at `r` to a fresh uniform `x : α` between `A₁` and `A₂`. -/
noncomputable def reprogProbReprog {ι V W α κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Fintype κ]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q₁ : ℕ)
    (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (post : (ι → α) → ι → α → ValueState ι V W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (ι → α) → ι → α → Matrix κ κ ℂ) : ℝ :=
  𝔼 H : ι → α, 𝔼 x : α, 𝔼 r : ι,
    (acceptProj (Function.update H r x) r x *
      pureState (post (Function.update H r x) r x
        (runValue step (U r) (ψ₀ r) H q₁))).trace.re

theorem reprogProbReprog_eq {ι V W α κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Fintype κ]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q₁ : ℕ) (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (post : (ι → α) → ι → α → ValueState ι V W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (ι → α) → ι → α → Matrix κ κ ℂ) :
    reprogProbReprog step q₁ ψ₀ U post acceptProj =
      𝔼 H : ι → α, 𝔼 x : α, 𝔼 r : ι,
        (acceptProj (Function.update H r x) r x *
          pureState (post (Function.update H r x) r x
            (runValue step (U r) (ψ₀ r) H q₁))).trace.re := by
  rfl

/-- Extractor probability `P_C` in Lemma 13 (`main.tex:588`): pick `j ∈ Fin q` uniformly at random,
run `A₁^H(r)` until the `j`-th query (returning `⊥` if `j ≥ q₁`), measure the query argument in
the computational basis, and output the probability that the measured outcome equals `r`. -/
noncomputable def reprogExtractorProb {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q q₁ : ℕ)
    (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) : ℝ :=
  𝔼 H : ι → α, 𝔼 r : ι, 𝔼 j : Fin q,
    if j.1 < q₁ then ‖querySlice r (runValue step (U r) (ψ₀ r) H j.1)‖ ^ 2 else 0

theorem reprogExtractorProb_eq {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (q q₁ : ℕ) (ψ₀ : ι → ValueState ι V W)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    reprogExtractorProb step q q₁ ψ₀ U =
      𝔼 H : ι → α, 𝔼 r : ι, 𝔼 j : Fin q,
        if j.1 < q₁ then ‖querySlice r (runValue step (U r) (ψ₀ r) H j.1)‖ ^ 2 else 0 := by
  rfl

theorem abs_expect_le_expect_abs {β : Type*} [Fintype β] (f : β → ℝ) :
    |𝔼 b : β, f b| ≤ 𝔼 b : β, |f b| := by
  simp only [Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem sq_expect_le_expect_sq {β : Type*} [Fintype β] [Nonempty β] (f : β → ℝ) :
    (𝔼 b : β, f b) ^ 2 ≤ 𝔼 b : β, (f b) ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow]
  have hc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.card_univ] at hcs
  rw [div_le_div_iff₀ (sq_pos_of_pos hc) hc]
  nlinarith

/-- **Lemma 13 (`\label{unr14:reprogrammable}`, Unruh 2014 Lemma 3, `main.tex:583-591`)**:
for any two-stage quantum oracle algorithm `(A₁, A₂)` where `A₁` performs `q₁ ≤ q` coherent queries
to `H`, `|P_A^1 - P_A^2| ≤ 2 * q * √(P_C)`. -/
theorem unruh_reprogrammable_oracle {ι V W α κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype V] [Fintype W]
    [Fintype α] [Nonempty α] [Fintype κ] [DecidableEq κ]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    {q q₁ : ℕ} (hq₁ : q₁ ≤ q)
    (ψ₀ : ι → ValueState ι V W) (hψ₀ : ∀ r : ι, ‖ψ₀ r‖ = 1)
    (U : ι → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (post : (ι → α) → ι → α → ValueState ι V W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (ι → α) → ι → α → Matrix κ κ ℂ)
    (hProj : ∀ G r y, IsOrthProj (acceptProj G r y)) :
    |reprogProbReal step q₁ ψ₀ U post acceptProj -
      reprogProbReprog step q₁ ψ₀ U post acceptProj| ≤
      2 * (q : ℝ) * Real.sqrt (reprogExtractorProb step q q₁ ψ₀ U) := by
  classical
  have hP2_eq :
      reprogProbReprog step q₁ ψ₀ U post acceptProj =
        𝔼 r : ι, 𝔼 hv : (ι → α) × α,
          (acceptProj hv.1 r (hv.1 r) *
            pureState (post hv.1 r (hv.1 r)
              (runValue step (U r) (ψ₀ r) (Function.update hv.1 r hv.2) q₁))).trace.re := by
    unfold reprogProbReprog
    have hpack :
        (𝔼 H : ι → α, 𝔼 x : α, 𝔼 r : ι,
          (acceptProj (Function.update H r x) r x *
            pureState (post (Function.update H r x) r x
              (runValue step (U r) (ψ₀ r) H q₁))).trace.re) =
        𝔼 r : ι, 𝔼 hv : (ι → α) × α,
          (acceptProj (Function.update hv.1 r hv.2) r hv.2 *
            pureState (post (Function.update hv.1 r hv.2) r hv.2
              (runValue step (U r) (ψ₀ r) hv.1 q₁))).trace.re := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
      have hcard : ∀ (a b c : ℝ), ((a / b) / c) = a / (b * c) := fun a b c => div_div a b c
      simp_rw [← Finset.sum_div, hcard]
      have hsw1 : ∀ H : ι → α,
          (∑ x : α, ∑ r : ι,
            (acceptProj (Function.update H r x) r x *
              pureState (post (Function.update H r x) r x
                (runValue step (U r) (ψ₀ r) H q₁))).trace.re) =
          ∑ r : ι, ∑ x : α,
            (acceptProj (Function.update H r x) r x *
              pureState (post (Function.update H r x) r x
                (runValue step (U r) (ψ₀ r) H q₁))).trace.re := fun _ => Finset.sum_comm
      simp_rw [hsw1]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type]
      · ring
    rw [hpack]
    refine Finset.expect_congr rfl fun r _ => ?_
    let g : (ι → α) × α → (ι → α) × α := fun hv => (Function.update hv.1 r hv.2, hv.1 r)
    have hg : Function.Involutive g := by
      rintro ⟨H, x⟩
      simp [g]
    exact Fintype.expect_equiv hg.toPerm _ _ fun ⟨H, x⟩ => by
      simp [g, Function.Involutive.toPerm]
  have hexp_const_rhs : ∀ (f : (ι → α) → ι → ℝ),
      (𝔼 H : ι → α, 𝔼 r : ι, f H r) = 𝔼 r : ι, 𝔼 hv : (ι → α) × α, f hv.1 r := by
    intro f
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type]
    have hcard_α : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_ι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_H : (Fintype.card (ι → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconst : ∀ r : ι, (∑ H : ι → α, ∑ _x : α, f H r) =
        (Fintype.card α : ℝ) * ∑ H : ι → α, f H r := fun r => by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hconst, ← Finset.sum_div, div_div]
    rw [Finset.sum_comm]
    field_simp
    rw [← Finset.mul_sum]
    ring
  have hP1_eq :
      reprogProbReal step q₁ ψ₀ U post acceptProj =
        𝔼 r : ι, 𝔼 hv : (ι → α) × α,
          (acceptProj hv.1 r (hv.1 r) *
            pureState (post hv.1 r (hv.1 r)
              (runValue step (U r) (ψ₀ r) hv.1 q₁))).trace.re :=
    hexp_const_rhs _
  have hstep_le :
      |reprogProbReal step q₁ ψ₀ U post acceptProj -
        reprogProbReprog step q₁ ψ₀ U post acceptProj| ≤
      2 * (𝔼 H : ι → α, 𝔼 r : ι,
        ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) := by
    rw [hP1_eq, hP2_eq]
    let d (r : ι) (hv : (ι → α) × α) : ℝ :=
      (acceptProj hv.1 r (hv.1 r) *
        pureState (post hv.1 r (hv.1 r) (runValue step (U r) (ψ₀ r) hv.1 q₁))).trace.re -
      (acceptProj hv.1 r (hv.1 r) *
        pureState (post hv.1 r (hv.1 r)
          (runValue step (U r) (ψ₀ r) (Function.update hv.1 r hv.2) q₁))).trace.re
    have hsub :
        (𝔼 r : ι, 𝔼 hv : (ι → α) × α,
          (acceptProj hv.1 r (hv.1 r) *
            pureState (post hv.1 r (hv.1 r) (runValue step (U r) (ψ₀ r) hv.1 q₁))).trace.re) -
        (𝔼 r : ι, 𝔼 hv : (ι → α) × α,
          (acceptProj hv.1 r (hv.1 r) *
            pureState (post hv.1 r (hv.1 r)
              (runValue step (U r) (ψ₀ r) (Function.update hv.1 r hv.2) q₁))).trace.re) =
        𝔼 r : ι, 𝔼 hv : (ι → α) × α, d r hv := by
      simp only [d, Fintype.expect_eq_sum_div_card, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hsub]
    have hmain : ∀ (D B : ι → (ι → α) × α → ℝ), (∀ r hv, |D r hv| ≤ B r hv) →
        |𝔼 r : ι, 𝔼 hv : (ι → α) × α, D r hv| ≤ 𝔼 r : ι, 𝔼 hv : (ι → α) × α, B r hv := by
      intro D B hDB
      calc
        |𝔼 r : ι, 𝔼 hv : (ι → α) × α, D r hv|
            ≤ 𝔼 r : ι, |𝔼 hv : (ι → α) × α, D r hv| := abs_expect_le_expect_abs _
        _ ≤ 𝔼 r : ι, 𝔼 hv : (ι → α) × α, |D r hv| :=
              Finset.expect_le_expect fun r _ => abs_expect_le_expect_abs _
        _ ≤ 𝔼 r : ι, 𝔼 hv : (ι → α) × α, B r hv :=
              Finset.expect_le_expect fun r _ => Finset.expect_le_expect fun hv _ => hDB r hv
    calc
      |𝔼 r : ι, 𝔼 hv : (ι → α) × α, d r hv|
          ≤ 𝔼 r : ι, 𝔼 hv : (ι → α) × α,
              2 * ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) hv.1 t)‖ := by
            refine hmain d _ fun r ⟨H, x⟩ => ?_
            have ha : ‖post H r (H r) (runValue step (U r) (ψ₀ r) H q₁)‖ = 1 := by
              rw [LinearIsometry.norm_map, norm_runValue, hψ₀ r]
            have hb : ‖post H r (H r)
                (runValue step (U r) (ψ₀ r) (Function.update H r x) q₁)‖ = 1 := by
              rw [LinearIsometry.norm_map, norm_runValue, hψ₀ r]
            have h1 := abs_re_trace_orthProj_pureState_sub_le (hProj H r (H r)) ha hb
            rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev] at h1
            exact h1.trans (norm_runValue_update_sub_le step H (U r) (ψ₀ r) r x q₁)
      _ = 2 * (𝔼 H : ι → α, 𝔼 r : ι,
            ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) := by
            rw [← hexp_const_rhs (fun H r =>
              2 * ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖)]
            simp only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, ← Finset.sum_div,
              mul_div_assoc]
  by_cases hq0 : q = 0
  · have hq1_zero : q₁ = 0 := by omega
    subst hq0; subst hq1_zero
    simp only [Finset.range_zero, Finset.sum_empty, Fintype.expect_const, mul_zero,
      Nat.cast_zero, zero_mul] at hstep_le ⊢
    exact hstep_le
  · have hPC_eq :
        (q : ℝ) * reprogExtractorProb step q q₁ ψ₀ U =
          𝔼 H : ι → α, 𝔼 r : ι,
            ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖ ^ 2 := by
      unfold reprogExtractorProb
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      simp_rw [← Finset.sum_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ hq_ne]
      congr 2
      refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun j : Fin q => j.1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro t ht
        have ht1 : t < q₁ := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_of_lt_of_le ht1 hq₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩, rfl⟩
      · intro _ _; rfl
    have hA_sq :
        (𝔼 H : ι → α, 𝔼 r : ι,
          ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) ^ 2 ≤
        (q : ℝ) ^ 2 * reprogExtractorProb step q q₁ ψ₀ U := by
      calc
        (𝔼 H : ι → α, 𝔼 r : ι,
            ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) ^ 2
            ≤ 𝔼 H : ι → α, (𝔼 r : ι,
                ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) ^ 2 :=
              sq_expect_le_expect_sq _
        _ ≤ 𝔼 H : ι → α, 𝔼 r : ι,
              (∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) ^ 2 :=
              Finset.expect_le_expect fun _ _ => sq_expect_le_expect_sq _
        _ ≤ 𝔼 H : ι → α, 𝔼 r : ι,
              (q₁ : ℝ) * ∑ t ∈ Finset.range q₁,
                ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖ ^ 2 := by
              refine Finset.expect_le_expect fun H _ => Finset.expect_le_expect fun r _ => ?_
              simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range q₁)
                (f := fun t => ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖)
        _ = (q₁ : ℝ) * (𝔼 H : ι → α, 𝔼 r : ι,
              ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖ ^ 2) := by
              simp only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc]
        _ = (q₁ : ℝ) * ((q : ℝ) * reprogExtractorProb step q q₁ ψ₀ U) := by rw [← hPC_eq]
        _ ≤ (q : ℝ) * ((q : ℝ) * reprogExtractorProb step q q₁ ψ₀ U) := by
              have hPC_nonneg : 0 ≤ reprogExtractorProb step q q₁ ψ₀ U := by
                unfold reprogExtractorProb
                refine Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
                  Finset.expect_nonneg fun j _ => by split_ifs <;> positivity
              gcongr
        _ = (q : ℝ) ^ 2 * reprogExtractorProb step q q₁ ψ₀ U := by ring
    have hA_le :
        (𝔼 H : ι → α, 𝔼 r : ι,
          ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) ≤
        (q : ℝ) * Real.sqrt (reprogExtractorProb step q q₁ ψ₀ U) := by
      have hsqrt := Real.le_sqrt_of_sq_le hA_sq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg q)] at hsqrt
      exact hsqrt
    calc
      |reprogProbReal step q₁ ψ₀ U post acceptProj -
        reprogProbReprog step q₁ ψ₀ U post acceptProj|
          ≤ 2 * (𝔼 H : ι → α, 𝔼 r : ι,
              ∑ t ∈ Finset.range q₁, ‖querySlice r (runValue step (U r) (ψ₀ r) H t)‖) := hstep_le
      _ ≤ 2 * ((q : ℝ) * Real.sqrt (reprogExtractorProb step q q₁ ψ₀ U)) :=
            mul_le_mul_of_nonneg_left hA_le (by norm_num)
      _ = 2 * (q : ℝ) * Real.sqrt (reprogExtractorProb step q q₁ ψ₀ U) := by ring

/-- Bitstring XOR-oracle specialization of **Lemma 13 (`\label{unr14:reprogrammable}`,
`main.tex:583-591`)** for `H : BitString ℓ → BitString n` with `U_H |r⟩|b⟩ = |r⟩|b ⊕ H(r)⟩`. -/
theorem unruh_reprogrammable_oracle_bitstring {ℓ n : ℕ} {W κ : Type*}
    [Fintype W] [Fintype κ] [DecidableEq κ]
    {q q₁ : ℕ} (hq₁ : q₁ ≤ q)
    (ψ₀ : BitString ℓ → ValueState (BitString ℓ) (BitString n) W)
    (hψ₀ : ∀ r, ‖ψ₀ r‖ = 1)
    (U : BitString ℓ → ℕ →
      ValueState (BitString ℓ) (BitString n) W →ₗᵢ[ℂ] ValueState (BitString ℓ) (BitString n) W)
    (post : (BitString ℓ → BitString n) → BitString ℓ → BitString n →
      ValueState (BitString ℓ) (BitString n) W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (acceptProj : (BitString ℓ → BitString n) → BitString ℓ → BitString n → Matrix κ κ ℂ)
    (hProj : ∀ G r y, IsOrthProj (acceptProj G r y)) :
    |reprogProbReal addStep q₁ ψ₀ U post acceptProj -
      reprogProbReprog addStep q₁ ψ₀ U post acceptProj| ≤
      2 * (q : ℝ) * Real.sqrt (reprogExtractorProb addStep q q₁ ψ₀ U) :=
  unruh_reprogrammable_oracle addStep hq₁ ψ₀ hψ₀ U post acceptProj hProj

end Papers.arxiv_2410_22157
