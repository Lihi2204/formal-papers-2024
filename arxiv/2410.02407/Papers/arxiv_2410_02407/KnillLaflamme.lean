module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.BranchingRules

/-!
# Reduced Knill–Laflamme Conditions and Heisenberg–Weyl Symmetry

Formalization of Section III of Uy and Gangloff (`arXiv:2410.02407v1`) and Sections II–III of the
Supplemental Material under standard Lean axioms.

## Main declarations

- `opX_pow_symBasisVec`, `opX_pow_d`, `opZ_codeWord`, `codeWord_repr_eq`,
  `codeWord_eq_of_zero_eq`, `mkCodeFromZero`, `mkCodeFromZero_isQuditCode`.
- `symUnitVec`, `inner_symUnitVec`, `symUnitVec_orthonormal`, `stepWeight`,
  `opD_symBasisVec`, `opS_symBasisVec`, `opA_symBasisVec`, `opS_symUnitVec`, `opA_symUnitVec`.
- `opZ_eigenspace_orthogonal` (Lemma S1), `symRepOp_conj_lieDerivation`, `hw_sym_opS`,
  `hw_sym_opA`, `hw_sym_opD`, `hw_sym_opZ_opS` (Lemma 4).
- `reduced_kl_conditions` (repaired Theorem 5).

## Source correspondence

- `ms.tex:284–288`: uniqueness from `|0̄⟩` (`codeWord_eq_of_zero_eq`) and code construction
  (`mkCodeFromZero`).
- `ms.tex:314–324` (`\label{Heisenberg-Weyl symmetry}`, Lemma 4): `hw_sym_opS`, `hw_sym_opA`,
  `hw_sym_opD`, `hw_sym_opZ_opS`.
- `ms.tex:331–340` (Theorem 5): repaired sufficiency `reduced_kl_conditions` using `(C1)`–`(C5)`.
- `supplement.tex:176–239` (Lemmas S1 & S2): `opZ_eigenspace_orthogonal`, `opS_symBasisVec`,
  `opD_symBasisVec`.

## Formalization Notes

- Unrepaired Theorem 5 (`ms.tex:331–340`) omits `(C5)` and does not hold for general non-sparse
  codes; see `Theorem5Counterexample.lean` for a counterexample at `d = 3`, `N = 16`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Operator actions, unit vectors, and code construction (Lemmas S1 & S2) -/

theorem shiftWeight_add {d N : ℕ} [NeZero d] (u : WeightVec d N) (a b : ZMod d) :
    shiftWeight (shiftWeight u a) b = shiftWeight u (a + b) :=
  shiftWeight_shiftWeight u a b

private theorem symRepOp_pow {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ) (k : ℕ) :
    symRepOp (d := d) (N := N) (M ^ k) = (symRepOp M) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, symRepOp_one]; rfl
  | succ n ih => rw [pow_succ, pow_succ, symRepOp_mul, ih]; rfl

private theorem quditShift_conjTranspose_mul {d : ℕ} [NeZero d] :
    (Matrix.quditShift d)ᴴ * Matrix.quditShift d = 1 := by
  simpa [Matrix.weylHeisenberg_one_zero] using
    Matrix.weylHeisenberg_conjTranspose_mul_self (p := d) 1 0

private theorem quditShift_mul_conjTranspose {d : ℕ} [NeZero d] :
    Matrix.quditShift d * (Matrix.quditShift d)ᴴ = 1 := by
  simpa [Matrix.weylHeisenberg_one_zero] using
    Matrix.weylHeisenberg_mul_conjTranspose_self (p := d) 1 0

private theorem quditPhase_conjTranspose_mul {d : ℕ} [NeZero d] :
    (Matrix.quditPhase d)ᴴ * Matrix.quditPhase d = 1 := by
  simpa [Matrix.weylHeisenberg_zero_one] using
    Matrix.weylHeisenberg_conjTranspose_mul_self (p := d) 0 1

/-- Action of `X̄_d^k` on a symmetric basis vector. -/
theorem opX_pow_symBasisVec {d N : ℕ} [NeZero d] (u : WeightVec d N) (k : ℕ) :
    (opX d N ^ k) (symBasisVec u) = symBasisVec (shiftWeight u (k : ZMod d)) := by
  induction k with
  | zero => simp [shiftWeight_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, opX_symBasisVec, shiftWeight_add, Nat.cast_succ]

/-- Order identity `X̄_d^d = 1` on `Sym^N(ℂ^d)`. -/
theorem opX_pow_d (d N : ℕ) [NeZero d] : opX d N ^ d = 1 := by
  rw [opX_def, ← symRepOp_pow, Matrix.quditShift_pow_self, symRepOp_one]; rfl

/-- Unitarity of `X̄_d` on `Sym^N(ℂ^d)`. -/
theorem inner_opX_opX {d N : ℕ} [NeZero d] (ψ φ : symSpace d N) :
    ⟪opX d N ψ, opX d N φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [opX_def, inner_symRepOp_left, ← LinearMap.comp_apply, ← symRepOp_mul,
    quditShift_conjTranspose_mul, symRepOp_one, LinearMap.id_apply]

/-- Adjoint identity `⟨X̄_d ψ, φ⟩ = ⟨ψ, X̄_d^{d-1} φ⟩`. -/
theorem inner_opX_left {d N : ℕ} [NeZero d] (ψ φ : symSpace d N) :
    ⟪opX d N ψ, φ⟫_ℂ = ⟪ψ, (opX d N ^ (d - 1)) φ⟫_ℂ := by
  have hd : 1 + (d - 1) = d := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
  have h1 : opX d N ((opX d N ^ (d - 1)) φ) = φ := by
    calc opX d N ((opX d N ^ (d - 1)) φ) = (opX d N ^ (1 + (d - 1))) φ := by
            rw [pow_add, pow_one]; rfl
      _ = (opX d N ^ d) φ := by rw [hd]
      _ = φ := by rw [opX_pow_d]; rfl
  conv_lhs => rw [← h1]
  exact inner_opX_opX ψ ((opX d N ^ (d - 1)) φ)

/-- Unitarity of powers `X̄_d^k` on `Sym^N(ℂ^d)`. -/
theorem inner_opX_pow_opX_pow {d N : ℕ} [NeZero d] (k : ℕ) (ψ φ : symSpace d N) :
    ⟪(opX d N ^ k) ψ, (opX d N ^ k) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, inner_opX_opX, ih]

/-- Unitarity of `Z̄_d` on `Sym^N(ℂ^d)`. -/
theorem inner_opZ_opZ {d N : ℕ} [NeZero d] (ψ φ : symSpace d N) :
    ⟪opZ d N ψ, opZ d N φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [opZ_def, inner_symRepOp_left, ← LinearMap.comp_apply, ← symRepOp_mul,
    quditPhase_conjTranspose_mul, symRepOp_one, LinearMap.id_apply]

private theorem opZ_opX_comm {d N : ℕ} [NeZero d] (ψ : symSpace d N) :
    opZ d N (opX d N ψ) =
      WeylHeisenberg.rootOfUnity (N : ZMod d) • opX d N (opZ d N ψ) := by
  have hsum : ψ = ∑ u : WeightVec d N, (symBasis d N).repr ψ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  rw [hsum]
  simp only [map_sum, map_smul, opX_symBasisVec, opZ_symBasisVec, Finset.smul_sum, smul_smul,
    weightedSum_shiftWeight, one_mul, WeylHeisenberg.rootOfUnity_add]
  refine Finset.sum_congr rfl fun u _ => by congr 1; ring

private theorem opZ_opX_pow_comm {d N : ℕ} [NeZero d] (k : ℕ) (ψ : symSpace d N) :
    opZ d N ((opX d N ^ k) ψ) =
      WeylHeisenberg.rootOfUnity ((N : ZMod d) * (k : ZMod d)) •
        (opX d N ^ k) (opZ d N ψ) := by
  induction k with
  | zero => simp [WeylHeisenberg.rootOfUnity_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, opZ_opX_comm, ih, map_smul, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 2; push_cast; ring

/-- Action of `X̄_d^m` on codewords of a covariant qudit code. -/
theorem opX_pow_codeWord {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (k : ZMod d) (m : ℕ) :
    (opX d N ^ m) (C (logicalKet k)) = C (logicalKet (k + (m : ZMod d))) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ((isQuditCode_iff C).mp hC).2, Nat.cast_succ, add_assoc]

/-- Codeword `|k̄⟩` obtained by shifting `|0̄⟩` by `X̄_d^{k.val}`. -/
theorem opX_val_codeWord_zero {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (k : ZMod d) :
    (opX d N ^ k.val) (C (logicalKet 0)) = C (logicalKet k) := by
  rw [opX_pow_codeWord hC, zero_add, ZMod.natCast_zmod_val]

/-- Phase eigenvalue of codewords under `Z̄_d`: `Z̄_d |k̄⟩ = ζ_d^{Nk} |k̄⟩`. -/
theorem opZ_codeWord {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (k : ZMod d) :
    opZ d N (C (logicalKet k)) =
      WeylHeisenberg.rootOfUnity ((N : ZMod d) * k) • C (logicalKet k) := by
  rw [← opX_val_codeWord_zero hC k, opZ_opX_pow_comm, ((isQuditCode_iff C).mp hC).1,
    ZMod.natCast_zmod_val]

/-- Support of any `Z̄_d`-eigenvector with eigenvalue `ζ_d^a` lies inside `U_{d,N,a}`. -/
theorem symSupport_subset_Uset_of_opZ_eig {d N : ℕ} [NeZero d] {ψ : symSpace d N} {a : ZMod d}
    (hZ : opZ d N ψ = WeylHeisenberg.rootOfUnity a • ψ) :
    symSupport ψ ⊆ Uset d N a := by
  intro u hu
  rw [mem_symSupport_iff] at hu
  rw [mem_Uset_iff]
  have hsum : ψ = ∑ v : WeightVec d N, (symBasis d N).repr ψ v • symBasisVec v := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  have hrepr_sum : ∀ (s : Finset (WeightVec d N)) (g : WeightVec d N → symSpace d N)
      (w : WeightVec d N),
      (symBasis d N).repr (∑ v ∈ s, g v) w = ∑ v ∈ s, (symBasis d N).repr (g v) w := by
    intro s g w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  have hrepr : (symBasis d N).repr (opZ d N ψ) u =
      WeylHeisenberg.rootOfUnity (weightedSum u) * (symBasis d N).repr ψ u := by
    conv_lhs => rw [hsum]
    rw [map_sum, hrepr_sum]
    rw [Finset.sum_eq_single u]
    · rw [map_smul, opZ_symBasisVec, smul_comm, map_smul, map_smul, ← symBasis_apply u,
        Module.Basis.repr_self]
      simp [mul_comm]
    · intro v _ hvu
      rw [map_smul, opZ_symBasisVec, smul_comm, map_smul, map_smul, ← symBasis_apply v,
        Module.Basis.repr_self]
      simp [hvu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hZ, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
  exact (WeylHeisenberg.rootOfUnity_injective (mul_right_cancel₀ hu hrepr)).symm

/-- Support of a `Z̄_d`-fixed state lies in `U_{d,N,0}`. -/
theorem symSupport_codeWord_zero_subset_Uset {d N : ℕ} [NeZero d] {ψ : symSpace d N}
    (hZ : opZ d N ψ = ψ) : symSupport ψ ⊆ Uset d N 0 :=
  symSupport_subset_Uset_of_opZ_eig (by simpa [WeylHeisenberg.rootOfUnity_zero] using hZ)

/-- Symmetric-basis coefficients of `|k̄⟩` are cyclic shifts of those of `|0̄⟩`. -/
theorem codeWord_repr_eq {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (k : ZMod d) (u : WeightVec d N) :
    (symBasis d N).repr (C (logicalKet k)) u =
      (symBasis d N).repr (C (logicalKet 0)) (shiftWeight u (-k)) := by
  have hsum : C (logicalKet 0) =
      ∑ v : WeightVec d N, (symBasis d N).repr (C (logicalKet 0)) v • symBasisVec v := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr (C (logicalKet 0))).symm
  have hrepr_sum : ∀ (s : Finset (WeightVec d N)) (g : WeightVec d N → symSpace d N)
      (w : WeightVec d N),
      (symBasis d N).repr (∑ v ∈ s, g v) w = ∑ v ∈ s, (symBasis d N).repr (g v) w := by
    intro s g w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [← opX_val_codeWord_zero hC k]
  conv_lhs => rw [hsum]
  rw [map_sum, hrepr_sum]
  rw [Finset.sum_eq_single (shiftWeight u (-k))]
  · rw [map_smul, opX_pow_symBasisVec, ZMod.natCast_zmod_val, shiftWeight_add, neg_add_cancel,
      shiftWeight_zero, map_smul, ← symBasis_apply u, Module.Basis.repr_self]
    simp
  · intro v _ hv
    have hne : shiftWeight v k ≠ u := fun heq => hv (by
      rw [← heq, shiftWeight_add, add_neg_cancel, shiftWeight_zero])
    rw [map_smul, opX_pow_symBasisVec, ZMod.natCast_zmod_val, map_smul,
      ← symBasis_apply (shiftWeight v k), Module.Basis.repr_self]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A covariant qudit code is uniquely determined by `|0̄⟩` (`ms.tex:287`). -/
theorem codeWord_eq_of_zero_eq {d N : ℕ} [NeZero d]
    {C₁ C₂ : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (h₁ : IsQuditCode C₁) (h₂ : IsQuditCode C₂)
    (h0 : C₁ (logicalKet 0) = C₂ (logicalKet 0)) : C₁ = C₂ := by
  apply LinearIsometry.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hx : x = ∑ k : ZMod d, x k • logicalKet k := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, logicalKet_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [LinearIsometry.coe_toLinearMap, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← opX_val_codeWord_zero h₁ k, ← opX_val_codeWord_zero h₂ k, h0]

/-- Lemma S1 (`supplement.tex:176–182`): distinct `Z̄_d`-eigenspaces are orthogonal. -/
theorem opZ_eigenspace_orthogonal {d N : ℕ} [NeZero d] {u v : symSpace d N} {a b : ZMod d}
    (hu : opZ d N u = WeylHeisenberg.rootOfUnity a • u)
    (hv : opZ d N v = WeylHeisenberg.rootOfUnity b • v)
    (hab : a ≠ b) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : ⟪u, v⟫_ℂ = WeylHeisenberg.rootOfUnity (b - a) * ⟪u, v⟫_ℂ := by
    calc ⟪u, v⟫_ℂ = ⟪opZ d N u, opZ d N v⟫_ℂ := (inner_opZ_opZ u v).symm
      _ = ⟪WeylHeisenberg.rootOfUnity a • u, WeylHeisenberg.rootOfUnity b • v⟫_ℂ := by rw [hu, hv]
      _ = star (WeylHeisenberg.rootOfUnity a) * (WeylHeisenberg.rootOfUnity b * ⟪u, v⟫_ℂ) := by
          rw [inner_smul_left, inner_smul_right, ← Complex.star_def]
      _ = WeylHeisenberg.rootOfUnity (b - a) * ⟪u, v⟫_ℂ := by
          rw [WeylHeisenberg.rootOfUnity_star, ← mul_assoc, ← WeylHeisenberg.rootOfUnity_add,
            neg_add_eq_sub]
  have h2 : (WeylHeisenberg.rootOfUnity (b - a) - 1) * ⟪u, v⟫_ℂ = 0 := by linear_combination -h1
  have hne : WeylHeisenberg.rootOfUnity (b - a) - 1 ≠ 0 := fun hzero =>
    hab (sub_eq_zero.mp ((WeylHeisenberg.rootOfUnity_eq_one_iff (b - a)).mp
      (sub_eq_zero.mp hzero))).symm
  exact (mul_eq_zero.mp h2).resolve_left hne

private theorem opX_pow_mod {d N : ℕ} [NeZero d] (m : ℕ) :
    opX d N ^ m = opX d N ^ (m % d) := by
  conv_lhs => rw [← Nat.div_add_mod m d]
  rw [pow_add, pow_mul, opX_pow_d, one_pow, one_mul]

/-- Construct a Heisenberg–Weyl covariant qudit code from a unit `Z̄_d`-fixed state `ψ₀`
whenever `Nat.Coprime N d`. -/
noncomputable def mkCodeFromZero {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (ψ₀ : symSpace d N) (hnorm : ‖ψ₀‖ = 1) (hZ : opZ d N ψ₀ = ψ₀) :
    QuditSpace d →ₗᵢ[ℂ] symSpace d N := by
  let v : ZMod d → symSpace d N := fun k => (opX d N ^ k.val) ψ₀
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, v]
      rw [inner_opX_pow_opX_pow, inner_self_eq_norm_sq_to_K, hnorm]
      norm_num
    · simp only [hjk, ↓reduceIte, v]
      have hunit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hN
      refine opZ_eigenspace_orthogonal ?_ ?_ (fun h => hjk (hunit.mul_left_cancel h))
      · rw [opZ_opX_pow_comm, hZ, ZMod.natCast_zmod_val]
      · rw [opZ_opX_pow_comm, hZ, ZMod.natCast_zmod_val]
  let L : QuditSpace d →ₗ[ℂ] symSpace d N :=
    { toFun := fun x => ∑ k : ZMod d, x k • v k
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  refine LinearMap.isometryOfInner L fun x y => ?_
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, orthonormal_iff_ite.mp hv_ortho, mul_ite, mul_one, mul_zero]
  simp [PiLp.inner_apply, RCLike.inner_apply]

theorem mkCodeFromZero_apply_logicalKet {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (ψ₀ : symSpace d N) (hnorm : ‖ψ₀‖ = 1) (hZ : opZ d N ψ₀ = ψ₀) (k : ZMod d) :
    mkCodeFromZero hN ψ₀ hnorm hZ (logicalKet k) = (opX d N ^ k.val) ψ₀ := by
  change ∑ j : ZMod d, logicalKet k j • (opX d N ^ j.val) ψ₀ = (opX d N ^ k.val) ψ₀
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mkCodeFromZero_isQuditCode {d N : ℕ} [NeZero d] (hN : Nat.Coprime N d)
    (ψ₀ : symSpace d N) (hnorm : ‖ψ₀‖ = 1) (hZ : opZ d N ψ₀ = ψ₀) :
    IsQuditCode (mkCodeFromZero hN ψ₀ hnorm hZ) := by
  rw [isQuditCode_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero]; exact hZ
  · rw [mkCodeFromZero_apply_logicalKet, mkCodeFromZero_apply_logicalKet]
    have hstep : opX d N ((opX d N ^ k.val) ψ₀) = (opX d N ^ (k.val + 1)) ψ₀ := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hstep, opX_pow_mod]
    have hval : (k + 1).val = (k.val + 1) % d := by
      have hcast : ((k.val + 1 : ℕ) : ZMod d) = k + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast]
    rw [hval]

/-- Normalized symmetric basis vector `|u⟩ = (multinomial u)^{-1/2} |S_u⟩`. -/
noncomputable def symUnitVec {d N : ℕ} [NeZero d] (u : WeightVec d N) : symSpace d N :=
  ((Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)⁻¹) • symBasisVec u

theorem symUnitVec_def {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    symUnitVec u = ((Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)⁻¹) • symBasisVec u := by
  rfl

private theorem sqrt_multinomial_pos {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    0 < Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ u.1))

theorem symBasisVec_eq_smul_symUnitVec {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    symBasisVec u = (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ) • symUnitVec u := by
  rw [symUnitVec_def, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_multinomial_pos u))), one_smul]

/-- Orthonormality inner-product formula for `symUnitVec`. -/
theorem inner_symUnitVec {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    ⟪symUnitVec u, symUnitVec v⟫_ℂ = if u = v then 1 else 0 := by
  rw [symUnitVec_def, symUnitVec_def, inner_smul_left, inner_smul_right, inner_symBasisVec]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
    have hsq : (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ) *
        (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ) =
        (Nat.multinomial Finset.univ u.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.multinomial Finset.univ u.1))
    have hne : (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_multinomial_pos u))
    rw [← hsq]; field_simp [hne]
  · simp [huv]

/-- The family `{symUnitVec u}` is orthonormal in `Sym^N(ℂ^d)`. -/
theorem symUnitVec_orthonormal (d N : ℕ) [NeZero d] :
    Orthonormal ℂ (symUnitVec (d := d) (N := N)) := by
  rw [orthonormal_iff_ite]; exact inner_symUnitVec

theorem multinomial_shiftWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (δ : ZMod d) :
    Nat.multinomial Finset.univ (shiftWeight u δ).1 = Nat.multinomial Finset.univ u.1 := by
  have h1 := Nat.multinomial_spec Finset.univ (shiftWeight u δ).1
  have h2 := Nat.multinomial_spec Finset.univ u.1
  rw [(shiftWeight u δ).2] at h1
  rw [u.2] at h2
  have hprod : ∏ ξ : ZMod d, ((shiftWeight u δ).1 ξ).factorial =
      ∏ ξ : ZMod d, (u.1 ξ).factorial :=
    Fintype.prod_equiv (Equiv.subRight δ) _ _ fun ξ => by
      simp [shiftWeight_apply, Equiv.subRight_apply]
  rw [hprod] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    (h1.trans h2.symm)

theorem opX_symUnitVec {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    opX d N (symUnitVec u) = symUnitVec (shiftWeight u 1) := by
  rw [symUnitVec_def, symUnitVec_def, map_smul, opX_symBasisVec, multinomial_shiftWeight]

theorem opX_pow_symUnitVec {d N : ℕ} [NeZero d] (u : WeightVec d N) (k : ℕ) :
    (opX d N ^ k) (symUnitVec u) = symUnitVec (shiftWeight u (k : ZMod d)) := by
  rw [symUnitVec_def, symUnitVec_def, map_smul, opX_pow_symBasisVec, multinomial_shiftWeight]

theorem opZ_symUnitVec {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    opZ d N (symUnitVec u) = WeylHeisenberg.rootOfUnity (weightedSum u) • symUnitVec u := by
  rw [symUnitVec_def, map_smul, opZ_symBasisVec, smul_comm]

/-- Weight vector obtained from `u` by incrementing coordinate `p` and decrementing `q`. -/
def stepWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (p q : ZMod d)
    (hpq : p ≠ q) (hq : 0 < u.1 q) : WeightVec d N :=
  ⟨fun ξ => if ξ = p then u.1 p + 1 else if ξ = q then u.1 q - 1 else u.1 ξ, by
    have hqp : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have h1 : ∑ ξ : ZMod d, (if ξ = p then u.1 p + 1 else if ξ = q then u.1 q - 1 else u.1 ξ) =
        (u.1 p + 1) + ((u.1 q - 1) + ∑ ξ ∈ (Finset.univ.erase p).erase q, u.1 ξ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp]
      simp only [↓reduceIte, hpq.symm]
      congr 2
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      simp [(Finset.mem_erase.mp hξ).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1]
    have h2 : ∑ ξ : ZMod d, u.1 ξ =
        u.1 p + (u.1 q + ∑ ξ ∈ (Finset.univ.erase p).erase q, u.1 ξ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp]
    have hu2 : ∑ ξ : ZMod d, u.1 ξ = N := u.2
    rw [h1]
    rw [h2] at hu2
    omega⟩

@[simp]
theorem stepWeight_apply {d N : ℕ} [NeZero d] (u : WeightVec d N) (p q : ZMod d)
    (hpq : p ≠ q) (hq : 0 < u.1 q) (ξ : ZMod d) :
    (stepWeight u p q hpq hq).1 ξ =
      if ξ = p then u.1 p + 1 else if ξ = q then u.1 q - 1 else u.1 ξ := by
  rfl

theorem weightedSum_stepWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (p q : ZMod d)
    (hpq : p ≠ q) (hq : 0 < u.1 q) :
    weightedSum (stepWeight u p q hpq hq) = weightedSum u + p - q := by
  rw [weightedSum_def, weightedSum_def]
  have hqp : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp]
  have hrest : ∑ ξ ∈ (Finset.univ.erase p).erase q, ξ * ((stepWeight u p q hpq hq).1 ξ : ZMod d) =
      ∑ ξ ∈ (Finset.univ.erase p).erase q, ξ * (u.1 ξ : ZMod d) :=
    Finset.sum_congr rfl fun ξ hξ => by
      simp [stepWeight_apply, (Finset.mem_erase.mp hξ).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1]
  rw [hrest, stepWeight_apply, stepWeight_apply]
  simp only [↓reduceIte, hpq.symm, Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hq)]
  ring

/-- Lemma S2 (diagonal part, `supplement.tex:200`): `D̃_d^{(ℓ)} |S_u⟩ = (u_ℓ - u_{ℓ+1}) |S_u⟩`. -/
theorem opD_symBasisVec {d N : ℕ} [NeZero d] (l : ZMod d) (u : WeightVec d N) :
    opD l (symBasisVec u) = ((u.1 l : ℂ) - (u.1 (l + 1) : ℂ)) • symBasisVec u := by
  apply Subtype.ext; ext f
  rw [opD_def, lieDerivation_coe_apply]
  simp only [matD_apply, symBasisVec_coe_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  have hinner : ∀ m : Fin N,
      ∑ x : ZMod d, ((if f m = l ∧ x = l then (1 : ℂ) else 0) -
          (if f m = l + 1 ∧ x = l + 1 then 1 else 0)) *
          (if countOf (Function.update f m x) = u then 1 else 0) =
        ((if f m = l then (1 : ℂ) else 0) - (if f m = l + 1 then 1 else 0)) *
          (if countOf f = u then 1 else 0) := fun m => by
    rw [Finset.sum_eq_single (f m)]
    · simp only [Function.update_eq_self, and_self]
    · intro x _ hxf
      have h1 : ¬ (f m = l ∧ x = l) := fun ⟨a, b⟩ => hxf (b.trans a.symm)
      have h2 : ¬ (f m = l + 1 ∧ x = l + 1) := fun ⟨a, b⟩ => hxf (b.trans a.symm)
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Finset.sum_mul, Finset.sum_sub_distrib]
  by_cases hf : countOf f = u
  · simp only [hf, ↓reduceIte, mul_one]
    have hc : ∀ ξ : ZMod d, ∑ m : Fin N, (if f m = ξ then (1 : ℂ) else 0) = (u.1 ξ : ℂ) :=
      fun ξ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simpa [countOf_apply] using congrArg (fun w : WeightVec d N => (w.1 ξ : ℂ)) hf
    rw [hc l, hc (l + 1)]
  · simp [hf]

theorem opD_symUnitVec {d N : ℕ} [NeZero d] (l : ZMod d) (u : WeightVec d N) :
    opD l (symUnitVec u) = ((u.1 l : ℂ) - (u.1 (l + 1) : ℂ)) • symUnitVec u := by
  rw [symUnitVec_def, map_smul, opD_symBasisVec, smul_comm]

private theorem countOf_update_eq_iff {d N : ℕ} [NeZero d] {f : Fin N → ZMod d} {m : Fin N}
    {p q : ZMod d} (hpq : p ≠ q) (hfm : f m = p) (u : WeightVec d N) :
    countOf (Function.update f m q) = u ↔
      ∃ hq : 0 < u.1 q, countOf f = stepWeight u p q hpq hq := by
  have hrel : ∀ ξ : ZMod d,
      (countOf (Function.update f m q)).1 ξ + (if p = ξ then 1 else 0) =
        (countOf f).1 ξ + (if q = ξ then 1 else 0) := fun ξ => by
    simp only [countOf_apply, Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase _ (fun i : Fin N => if f i = ξ then 1 else 0) (Finset.mem_univ m),
      Function.update_self, hfm]
    have hrest : ∑ i ∈ Finset.univ.erase m, (if Function.update f m q i = ξ then 1 else 0) =
        ∑ i ∈ Finset.univ.erase m, (if f i = ξ then 1 else 0) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest]; omega
  have hf_pos : 0 < (countOf f).1 p := by
    rw [countOf_apply, Finset.card_pos]
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hfm⟩⟩
  constructor
  · intro h
    have hq : 0 < u.1 q := by
      have h1 := hrel q; rw [h] at h1
      simp only [hpq, ↓reduceIte] at h1; omega
    refine ⟨hq, ?_⟩
    ext ξ
    have h1 := hrel ξ; rw [h] at h1
    rw [stepWeight_apply]
    by_cases hξp : ξ = p
    · subst hξp; simp only [↓reduceIte, hpq.symm] at h1 ⊢; omega
    · by_cases hξq : ξ = q
      · subst hξq; simp only [hξp, ↓reduceIte, Ne.symm hξp] at h1 ⊢; omega
      · simp only [hξp, hξq, Ne.symm hξp, Ne.symm hξq, ↓reduceIte] at h1 ⊢; omega
  · rintro ⟨hq, hf⟩
    ext ξ
    have h1 := hrel ξ; rw [hf, stepWeight_apply] at h1
    by_cases hξp : ξ = p
    · subst hξp; simp only [↓reduceIte, hpq.symm] at h1 ⊢; omega
    · by_cases hξq : ξ = q
      · subst hξq; simp only [hξp, ↓reduceIte, Ne.symm hξp] at h1 ⊢; omega
      · simp only [hξp, hξq, Ne.symm hξp, Ne.symm hξq, ↓reduceIte] at h1 ⊢; omega

private def matSingle {d : ℕ} (p q : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun r c => if r = p ∧ c = q then 1 else 0

private theorem lieDerivation_matSingle_symBasisVec {d N : ℕ} [NeZero d] {p q : ZMod d}
    (hpq : p ≠ q) (u : WeightVec d N) :
    lieDerivation (matSingle p q) (symBasisVec u) =
      if hq : 0 < u.1 q then ((u.1 p + 1 : ℕ) : ℂ) • symBasisVec (stepWeight u p q hpq hq)
      else 0 := by
  apply Subtype.ext; ext f
  rw [lieDerivation_coe_apply]
  have hinner : ∀ m : Fin N,
      ∑ x : ZMod d,
        matSingle p q (f m) x * (symBasisVec u : MultiQuditSpace d N) (Function.update f m x) =
      if f m = p then (if countOf (Function.update f m q) = u then (1 : ℂ) else 0) else 0 :=
    fun m => by
      rw [Finset.sum_eq_single q]
      · simp only [matSingle, Matrix.of_apply, and_true, symBasisVec_coe_apply]; split_ifs <;> simp
      · intro x _ hxq; simp [matSingle, hxq]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  split_ifs with hq
  · simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, symBasisVec_coe_apply]
    by_cases hf : countOf f = stepWeight u p q hpq hq
    · simp only [hf, ↓reduceIte, mul_one]
      have hterm : ∀ m : Fin N,
          (if f m = p then (if countOf (Function.update f m q) = u then (1 : ℂ) else 0) else 0) =
            if f m = p then 1 else 0 := fun m => by
        by_cases hfm : f m = p
        · simp [hfm, (countOf_update_eq_iff hpq hfm u).mpr ⟨hq, hf⟩]
        · simp [hfm]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hp := congrArg (fun w : WeightVec d N => w.1 p) hf
      simp only [countOf_apply, stepWeight_apply, ↓reduceIte] at hp
      exact congrArg (Nat.cast (R := ℂ)) hp
    · simp only [hf, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hfm : f m = p
      · have hne : countOf (Function.update f m q) ≠ u := fun h =>
          hf ((countOf_update_eq_iff hpq hfm u).mp h).2
        simp [hfm, hne]
      · simp [hfm]
  · simp only [ZeroMemClass.coe_zero, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hfm : f m = p
    · have hne : countOf (Function.update f m q) ≠ u := fun h =>
        hq ((countOf_update_eq_iff hpq hfm u).mp h).1
      simp [hfm, hne]
    · simp [hfm]

/-- Lemma S2 (dit-flip part, `supplement.tex:199`): action of `S̃_d^{(p,q)}` on `|S_u⟩`. -/
theorem opS_symBasisVec {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q) (u : WeightVec d N) :
    opS p q (symBasisVec u) =
      (if hq : 0 < u.1 q then ((u.1 p + 1 : ℕ) : ℂ) • symBasisVec (stepWeight u p q hpq hq)
        else 0) +
      (if hp : 0 < u.1 p then ((u.1 q + 1 : ℕ) : ℂ) • symBasisVec (stepWeight u q p hpq.symm hp)
        else 0) := by
  have hmat : matS p q = matSingle p q + matSingle q p := by ext r c; simp [matS_apply, matSingle]
  rw [opS_def, hmat, lieDerivation_add, LinearMap.add_apply,
    lieDerivation_matSingle_symBasisVec hpq, lieDerivation_matSingle_symBasisVec hpq.symm]

/-- Action of `Ã_d^{(p,q)}` on `|S_u⟩`. -/
theorem opA_symBasisVec {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q) (u : WeightVec d N) :
    opA p q (symBasisVec u) =
      (if hq : 0 < u.1 q then
          (-Complex.I * ((u.1 p + 1 : ℕ) : ℂ)) • symBasisVec (stepWeight u p q hpq hq)
        else 0) +
      (if hp : 0 < u.1 p then
          (Complex.I * ((u.1 q + 1 : ℕ) : ℂ)) • symBasisVec (stepWeight u q p hpq.symm hp)
        else 0) := by
  have hmat : matA p q = (-Complex.I) • matSingle p q + Complex.I • matSingle q p := by
    ext r c
    simp only [matA_apply, Matrix.add_apply, Matrix.smul_apply, matSingle, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [opA_def, hmat, lieDerivation_add, LinearMap.add_apply, lieDerivation_smul,
    lieDerivation_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    lieDerivation_matSingle_symBasisVec hpq, lieDerivation_matSingle_symBasisVec hpq.symm]
  congr 1 <;> (split_ifs <;> simp [smul_smul])

/-- Multinomial ratio under a single weight step. -/
theorem multinomial_stepWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) {p q : ZMod d}
    (hpq : p ≠ q) (hq : 0 < u.1 q) :
    (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ) * (u.1 p + 1 : ℝ) =
      (Nat.multinomial Finset.univ u.1 : ℝ) * (u.1 q : ℝ) := by
  suffices hnat :
      Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 * (u.1 p + 1) =
        Nat.multinomial Finset.univ u.1 * u.1 q by exact_mod_cast hnat
  have h1 := Nat.multinomial_spec Finset.univ (stepWeight u p q hpq hq).1
  have h2 := Nat.multinomial_spec Finset.univ u.1
  rw [(stepWeight u p q hpq hq).2] at h1
  rw [u.2] at h2
  have hqp : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have hrest : ∏ ξ ∈ (Finset.univ.erase p).erase q, ((stepWeight u p q hpq hq).1 ξ).factorial =
      ∏ ξ ∈ (Finset.univ.erase p).erase q, (u.1 ξ).factorial :=
    Finset.prod_congr rfl fun ξ hξ => by
      simp [stepWeight_apply, (Finset.mem_erase.mp hξ).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1]
  have hfac : (u.1 q).factorial = u.1 q * (u.1 q - 1).factorial := by
    cases h : u.1 q with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _ hqp, hrest,
    stepWeight_apply, stepWeight_apply] at h1
  simp only [↓reduceIte, hpq.symm, Nat.factorial_succ] at h1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _ hqp, hfac] at h2
  have hpos : 0 < (u.1 p).factorial * (u.1 q - 1).factorial *
      ∏ ξ ∈ (Finset.univ.erase p).erase q, (u.1 ξ).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc _ = (u.1 p + 1) * (u.1 p).factorial * ((u.1 q - 1).factorial *
          ∏ ξ ∈ (Finset.univ.erase p).erase q, (u.1 ξ).factorial) *
          Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 := by ring
    _ = (u.1 p).factorial * (u.1 q * (u.1 q - 1).factorial *
          ∏ ξ ∈ (Finset.univ.erase p).erase q, (u.1 ξ).factorial) *
          Nat.multinomial Finset.univ u.1 := h1.trans h2.symm
    _ = _ := by ring

private theorem step_coeff_eq_sqrt {d N : ℕ} [NeZero d] (u : WeightVec d N) {p q : ZMod d}
    (hpq : p ≠ q) (hq : 0 < u.1 q) :
    ((Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)⁻¹) *
      ((u.1 p + 1 : ℕ) : ℂ) *
      (Real.sqrt (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ) : ℂ) =
      (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) := by
  have hreal :
      (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ))⁻¹ * ((u.1 p + 1 : ℕ) : ℝ) *
          Real.sqrt (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ) =
      Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) := by
    have hpos_u : 0 < Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) := sqrt_multinomial_pos u
    have hmul := multinomial_stepWeight u hpq hq
    have hsq : (((u.1 p + 1 : ℕ) : ℝ) *
        Real.sqrt (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ)) ^ 2 =
        (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) *
          Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; linear_combination (u.1 p + 1 : ℝ) * hmul
    have heq : ((u.1 p + 1 : ℕ) : ℝ) *
        Real.sqrt (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ) =
        Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) *
          Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) := by
      have hl : 0 ≤ ((u.1 p + 1 : ℕ) : ℝ) *
          Real.sqrt (Nat.multinomial Finset.univ (stepWeight u p q hpq hq).1 : ℝ) := by positivity
      have hr : 0 ≤ Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) *
          Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) := by positivity
      nlinarith
    rw [mul_assoc, heq]; field_simp [ne_of_gt hpos_u]
  exact_mod_cast hreal

/-- Action of `S̃_d^{(p,q)}` on an orthonormal symmetric basis vector `symUnitVec u`. -/
theorem opS_symUnitVec {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q) (u : WeightVec d N) :
    opS p q (symUnitVec u) =
      (if hq : 0 < u.1 q then
          (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ) •
            symUnitVec (stepWeight u p q hpq hq)
        else 0) +
      (if hp : 0 < u.1 p then
          (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ) •
            symUnitVec (stepWeight u q p hpq.symm hp)
        else 0) := by
  rw [symUnitVec_def, map_smul, opS_symBasisVec hpq, smul_add]
  congr 1
  · split_ifs with hq
    · rw [symBasisVec_eq_smul_symUnitVec, smul_smul, smul_smul, step_coeff_eq_sqrt u hpq hq]
    · simp
  · split_ifs with hp
    · rw [symBasisVec_eq_smul_symUnitVec, smul_smul, smul_smul, step_coeff_eq_sqrt u hpq.symm hp]
    · simp

/-- Action of `Ã_d^{(p,q)}` on an orthonormal symmetric basis vector `symUnitVec u`. -/
theorem opA_symUnitVec {d N : ℕ} [NeZero d] {p q : ZMod d} (hpq : p ≠ q) (u : WeightVec d N) :
    opA p q (symUnitVec u) =
      (if hq : 0 < u.1 q then
          (-Complex.I * (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ)) •
            symUnitVec (stepWeight u p q hpq hq)
        else 0) +
      (if hp : 0 < u.1 p then
          (Complex.I * (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ)) •
            symUnitVec (stepWeight u q p hpq.symm hp)
        else 0) := by
  rw [symUnitVec_def, map_smul, opA_symBasisVec hpq, smul_add]
  congr 1
  · split_ifs with hq
    · rw [symBasisVec_eq_smul_symUnitVec, smul_smul, smul_smul, ← step_coeff_eq_sqrt u hpq hq]
      congr 1; ring
    · simp
  · split_ifs with hp
    · rw [symBasisVec_eq_smul_symUnitVec, smul_smul, smul_smul, ← step_coeff_eq_sqrt u hpq.symm hp]
      congr 1; ring
    · simp

theorem opS_comm {d N : ℕ} [NeZero d] (p q : ZMod d) :
    opS (d := d) (N := N) p q = opS q p := by
  rw [opS_def, opS_def]; congr 1; ext r c; simp [matS_apply, add_comm]

theorem opD_comm {d N : ℕ} [NeZero d] (p q : ZMod d) :
    (opD (d := d) (N := N) p).comp (opD q) = (opD q).comp (opD p) := by
  apply (symBasis d N).ext; intro u
  simp only [LinearMap.comp_apply, symBasis_apply, opD_symBasisVec, map_smul, smul_smul, mul_comm]

theorem opD_opZ_comm {d N : ℕ} [NeZero d] (l : ZMod d) (ψ : symSpace d N) :
    opZ d N (opD l ψ) = opD l (opZ d N ψ) := by
  have hsum : ψ = ∑ u : WeightVec d N, (symBasis d N).repr ψ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  rw [hsum]
  simp only [map_sum, map_smul, opD_symBasisVec, opZ_symBasisVec]
  refine Finset.sum_congr rfl fun u _ => by congr 1; rw [smul_comm]

/-! ### Section 2: Lemma 4 — Heisenberg–Weyl symmetry of `su(d)` -/

/-- General unitary conjugation of a Lie-algebra derivation:
`(Uᴴ)^{⊗ N} G̃ U^{⊗ N} = (Uᴴ G U)~`. -/
theorem symRepOp_conj_lieDerivation {d N : ℕ} [NeZero d]
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : Uᴴ * U = 1)
    (G : Matrix (ZMod d) (ZMod d) ℂ) :
    (symRepOp (d := d) (N := N) Uᴴ).comp ((lieDerivation G).comp (symRepOp U)) =
      lieDerivation (Uᴴ * G * U) := by
  ext ψ f
  simp only [LinearMap.comp_apply, symRepOp_coe_apply, lieDerivation_coe_apply]
  let F : Fin N → (Fin N → ZMod d) → Fin N → ZMod d → ℂ := fun m g i y =>
    if i = m then Uᴴ (f m) y * ∑ x : ZMod d, G y x * U x (g m) else Uᴴ (f i) y * U y (g i)
  have hlhs :
      ∑ h : Fin N → ZMod d, (∏ i : Fin N, Uᴴ (f i) (h i)) *
          ∑ m : Fin N, ∑ x : ZMod d, G (h m) x *
            ∑ g : Fin N → ZMod d, (∏ i : Fin N, U (Function.update h m x i) (g i)) *
              (ψ : MultiQuditSpace d N) g =
      ∑ m : Fin N, ∑ g : Fin N → ZMod d,
        (∑ h : Fin N → ZMod d, ∏ i : Fin N, F m g i (h i)) * (ψ : MultiQuditSpace d N) g := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    trans ∑ h : Fin N → ZMod d, ∑ g : Fin N → ZMod d,
        (∏ i : Fin N, F m g i (h i)) * (ψ : MultiQuditSpace d N) g
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      have hFm : F m g m (h m) = Uᴴ (f m) (h m) * ∑ x : ZMod d, G (h m) x * U x (g m) := by
        simp [F]
      have hprod_erase : ∏ i ∈ Finset.univ.erase m, F m g i (h i) =
          (∏ i ∈ Finset.univ.erase m, Uᴴ (f i) (h i)) *
            (∏ i ∈ Finset.univ.erase m, U (h i) (g i)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i hi => by simp [F, (Finset.mem_erase.mp hi).1]
      rw [hFm, hprod_erase, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hupd : ∏ i ∈ Finset.univ.erase m, U (Function.update h m x i) (g i) =
          ∏ i ∈ Finset.univ.erase m, U (h i) (g i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      conv_lhs =>
        rw [← Finset.mul_prod_erase _ (fun i => Uᴴ (f i) (h i)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase _ (fun i => U (Function.update h m x i) (g i))
            (Finset.mem_univ m), Function.update_self, hupd]
      ring
    · rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  rw [hlhs]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfactor : ∀ g : Fin N → ZMod d,
      (∑ h : Fin N → ZMod d, ∏ i : Fin N, F m g i (h i)) =
        (Uᴴ * G * U) (f m) (g m) * ∏ i ∈ Finset.univ.erase m, (if f i = g i then (1 : ℂ) else 0) :=
    fun g => by
      rw [(Fintype.prod_sum (F m g)).symm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      congr 1
      · simp only [F, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [F, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU (f i)) (g i)
  simp_rw [hfactor]
  let s : Finset (Fin N → ZMod d) := Finset.univ.image (fun x : ZMod d => Function.update f m x)
  have hsum_sub :
      ∑ g : Fin N → ZMod d,
        ((Uᴴ * G * U) (f m) (g m) * ∏ i ∈ Finset.univ.erase m, (if f i = g i then (1 : ℂ) else 0)) *
          (ψ : MultiQuditSpace d N) g =
      ∑ g ∈ s,
        ((Uᴴ * G * U) (f m) (g m) * ∏ i ∈ Finset.univ.erase m, (if f i = g i then (1 : ℂ) else 0)) *
          (ψ : MultiQuditSpace d N) g := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hgs => ?_
    have hex : ∃ i ∈ Finset.univ.erase m, f i ≠ g i := by
      by_contra h; push Not at h
      apply hgs
      refine Finset.mem_image.mpr ⟨g m, Finset.mem_univ _, funext fun i => ?_⟩
      by_cases hi : i = m
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        exact h i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    obtain ⟨i, hi, hne⟩ := hex
    have hprod0 : (∏ i ∈ Finset.univ.erase m, (if f i = g i then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero hi (by simp [hne])
    rw [hprod0, mul_zero, zero_mul]
  rw [hsum_sub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.update_self]
    have hprod1 :
        ∏ i ∈ Finset.univ.erase m, (if f i = Function.update f m x i then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]; simp
    rw [hprod1, mul_one]
  · intro x _ y _ hxy
    simpa using congrFun hxy m

private theorem quditShift_conj_apply {d : ℕ} [NeZero d]
    (G : Matrix (ZMod d) (ZMod d) ℂ) (r c : ZMod d) :
    ((Matrix.quditShift d)ᴴ * G * Matrix.quditShift d) r c = G (r + 1) (c + 1) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.quditShift_apply]
  rw [Finset.sum_eq_single (c + 1)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (r + 1)]
    · simp
    · intro x _ hxr; simp [hxr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hyc; simp [hyc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lemma 4 (part 1, `ms.tex:318`): `X̄_d† S̃^{(j,k)} X̄_d = S̃^{(j-1,k-1)}`. -/
theorem hw_sym_opS {d N : ℕ} [NeZero d] (j k : ZMod d) :
    (symRepOp (d := d) (N := N) (Matrix.quditShift d)ᴴ).comp ((opS j k).comp (opX d N)) =
      opS (j - 1) (k - 1) := by
  rw [opX_def, opS_def, opS_def, symRepOp_conj_lieDerivation quditShift_conjTranspose_mul]
  congr 1; ext r c
  rw [quditShift_conj_apply, matS_apply, matS_apply]
  simp only [eq_sub_iff_add_eq]

/-- Lemma 4 (part 2, `ms.tex:319`): `X̄_d† Ã^{(j,k)} X̄_d = Ã^{(j-1,k-1)}`. -/
theorem hw_sym_opA {d N : ℕ} [NeZero d] (j k : ZMod d) :
    (symRepOp (d := d) (N := N) (Matrix.quditShift d)ᴴ).comp ((opA j k).comp (opX d N)) =
      opA (j - 1) (k - 1) := by
  rw [opX_def, opA_def, opA_def, symRepOp_conj_lieDerivation quditShift_conjTranspose_mul]
  congr 1; ext r c
  rw [quditShift_conj_apply, matA_apply, matA_apply]
  simp only [eq_sub_iff_add_eq]

/-- Lemma 4 (part 3, `ms.tex:320`): `X̄_d† D̃^{(ℓ)} X̄_d = D̃^{(ℓ-1)}`. -/
theorem hw_sym_opD {d N : ℕ} [NeZero d] (l : ZMod d) :
    (symRepOp (d := d) (N := N) (Matrix.quditShift d)ᴴ).comp ((opD l).comp (opX d N)) =
      opD (l - 1) := by
  rw [opX_def, opD_def, opD_def, symRepOp_conj_lieDerivation quditShift_conjTranspose_mul]
  congr 1; ext r c
  rw [quditShift_conj_apply, matD_apply, matD_apply]
  simp only [eq_sub_iff_add_eq, sub_add_cancel, add_left_inj]

/-- Lemma 4 (part 4, `ms.tex:321`):
`Z̄_d† S̃^{(j,k)} Z̄_d = Re(ζ_d^{k-j}) S̃^{(j,k)} - Im(ζ_d^{k-j}) Ã^{(j,k)}`. -/
theorem hw_sym_opZ_opS {d N : ℕ} [NeZero d] (j k : ZMod d) :
    (symRepOp (d := d) (N := N) (Matrix.quditPhase d)ᴴ).comp ((opS j k).comp (opZ d N)) =
      (((WeylHeisenberg.rootOfUnity (k - j)).re : ℂ) • opS j k) -
      (((WeylHeisenberg.rootOfUnity (k - j)).im : ℂ) • opA j k) := by
  rw [opZ_def, opS_def, opA_def, symRepOp_conj_lieDerivation quditPhase_conjTranspose_mul,
    sub_eq_add_neg, ← neg_smul, ← lieDerivation_smul, ← lieDerivation_smul, ← lieDerivation_add]
  congr 1; ext r c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.quditPhase_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matS_apply, matA_apply]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      have hz : WeylHeisenberg.rootOfUnity (k - j) =
          ((WeylHeisenberg.rootOfUnity (k - j)).re : ℂ) +
          ((WeylHeisenberg.rootOfUnity (k - j)).im : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
      have hz' : WeylHeisenberg.rootOfUnity (j - k) =
          ((WeylHeisenberg.rootOfUnity (k - j)).re : ℂ) -
          ((WeylHeisenberg.rootOfUnity (k - j)).im : ℂ) * Complex.I := by
        have h1 : WeylHeisenberg.rootOfUnity (j - k) =
            star (WeylHeisenberg.rootOfUnity (k - j)) := by
          rw [WeylHeisenberg.rootOfUnity_star, neg_sub]
        rw [h1]; apply Complex.ext <;> simp
      have hphase : star (WeylHeisenberg.rootOfUnity r) * WeylHeisenberg.rootOfUnity c =
          WeylHeisenberg.rootOfUnity (c - r) := by
        rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, neg_add_eq_sub]
      by_cases h1 : r = j ∧ c = k <;> by_cases h2 : r = k ∧ c = j
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨hjk, _⟩; subst hjk
        have hrr : star (WeylHeisenberg.rootOfUnity r) * WeylHeisenberg.rootOfUnity r = 1 := by
          simpa [WeylHeisenberg.rootOfUnity_zero] using hphase
        simp only [sub_self, WeylHeisenberg.rootOfUnity_zero, Complex.one_re, Complex.one_im,
          Complex.ofReal_one, and_self, ↓reduceIte, Complex.star_def] at hrr ⊢
        linear_combination 2 * hrr
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [h2, and_self, ↓reduceIte, add_zero, mul_one, Complex.star_def] at hphase ⊢
        linear_combination hphase + hz
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [h1, and_self, ↓reduceIte, zero_add, mul_one, Complex.star_def] at hphase ⊢
        linear_combination hphase + hz'
      · simp [h1, h2]
    · intro x _ hxr
      simp [hxr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hyc; simp [hyc]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem opX_comp_opX_conjTranspose {d N : ℕ} [NeZero d] :
    (opX d N).comp (symRepOp (Matrix.quditShift d)ᴴ) = LinearMap.id := by
  rw [opX_def, ← symRepOp_mul, quditShift_mul_conjTranspose, symRepOp_one]

private theorem opX_comm_of_conj {d N : ℕ} [NeZero d]
    {T T' : symSpace d N →ₗ[ℂ] symSpace d N}
    (h : (symRepOp (Matrix.quditShift d)ᴴ).comp (T.comp (opX d N)) = T') (ψ : symSpace d N) :
    T (opX d N ψ) = opX d N (T' ψ) := by
  have h1 := congrArg (fun S : symSpace d N →ₗ[ℂ] symSpace d N => opX d N (S ψ)) h
  have hid := congrArg (fun S : symSpace d N →ₗ[ℂ] symSpace d N => S (T (opX d N ψ)))
    (opX_comp_opX_conjTranspose (d := d) (N := N))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 hid
  rw [← hid, h1]

private theorem flipOp_opX_comm {d N : ℕ} [NeZero d] (Γ : FlipKind) (j k : ZMod d)
    (ψ : symSpace d N) :
    flipOp Γ j k (opX d N ψ) = opX d N (flipOp Γ (j - 1) (k - 1) ψ) := by
  cases Γ with
  | sym => simp only [flipOp_sym]; exact opX_comm_of_conj (hw_sym_opS j k) ψ
  | antisym => simp only [flipOp_antisym]; exact opX_comm_of_conj (hw_sym_opA j k) ψ

private theorem inner_shift_general {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (F₁ F₂ : ZMod d → symSpace d N →ₗ[ℂ] symSpace d N)
    (hF₁ : ∀ a ψ, F₁ a (opX d N ψ) = opX d N (F₁ (a - 1) ψ))
    (hF₂ : ∀ a ψ, F₂ a (opX d N ψ) = opX d N (F₂ (a - 1) ψ))
    (i r a₁ a₂ m : ZMod d) :
    ⟪F₁ a₁ (C (logicalKet (i + m))), F₂ a₂ (C (logicalKet (r + m)))⟫_ℂ =
      ⟪F₁ (a₁ - m) (C (logicalKet i)), F₂ (a₂ - m) (C (logicalKet r))⟫_ℂ := by
  suffices hnat : ∀ (n : ℕ) (b₁ b₂ : ZMod d),
      ⟪F₁ b₁ (C (logicalKet (i + (n : ZMod d)))), F₂ b₂ (C (logicalKet (r + (n : ZMod d))))⟫_ℂ =
        ⟪F₁ (b₁ - (n : ZMod d)) (C (logicalKet i)), F₂ (b₂ - (n : ZMod d)) (C (logicalKet r))⟫_ℂ by
    simpa [ZMod.natCast_zmod_val] using hnat m.val a₁ a₂
  intro n
  induction n with
  | zero => intro b₁ b₂; simp
  | succ k ih =>
    intro b₁ b₂
    have hstep : ∀ x : ZMod d,
        C (logicalKet (x + ((k + 1 : ℕ) : ZMod d))) =
          opX d N (C (logicalKet (x + (k : ZMod d)))) := fun x => by
      rw [((isQuditCode_iff C).mp hC).2, Nat.cast_succ, add_assoc]
    rw [hstep i, hstep r, hF₁, hF₂, inner_opX_opX, ih (b₁ - 1) (b₂ - 1)]
    simp [Nat.cast_succ, sub_sub, add_comm]

/-- Shift invariance of `S̃` matrix elements for covariant codes. -/
theorem inner_opS_shift {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (i r j k m : ZMod d) :
    ⟪C (logicalKet (i + m)), opS j k (C (logicalKet (r + m)))⟫_ℂ =
      ⟪C (logicalKet i), opS (j - m) (k - m) (C (logicalKet r))⟫_ℂ := by
  simpa [sub_eq_add_neg] using
    inner_shift_general hC (fun _ => LinearMap.id) (fun a => opS (j + a) (k + a))
      (fun _ _ => rfl)
      (fun a ψ => by simpa [add_sub_assoc] using opX_comm_of_conj (hw_sym_opS (j + a) (k + a)) ψ)
      i r 0 0 m

/-- Shift invariance of `Ã` matrix elements for covariant codes. -/
theorem inner_opA_shift {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (i r j k m : ZMod d) :
    ⟪C (logicalKet (i + m)), opA j k (C (logicalKet (r + m)))⟫_ℂ =
      ⟪C (logicalKet i), opA (j - m) (k - m) (C (logicalKet r))⟫_ℂ := by
  simpa [sub_eq_add_neg] using
    inner_shift_general hC (fun _ => LinearMap.id) (fun a => opA (j + a) (k + a))
      (fun _ _ => rfl)
      (fun a ψ => by simpa [add_sub_assoc] using opX_comm_of_conj (hw_sym_opA (j + a) (k + a)) ψ)
      i r 0 0 m

/-- Shift invariance of `D̃` matrix elements for covariant codes. -/
theorem inner_opD_shift {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (i r l m : ZMod d) :
    ⟪C (logicalKet (i + m)), opD l (C (logicalKet (r + m)))⟫_ℂ =
      ⟪C (logicalKet i), opD (l - m) (C (logicalKet r))⟫_ℂ := by
  simpa using inner_shift_general hC (fun _ => LinearMap.id) (fun a => opD a)
    (fun _ _ => rfl) (fun a ψ => opX_comm_of_conj (hw_sym_opD a) ψ) i r 0 l m

/-- Shift invariance of quadratic `D̃` matrix elements for covariant codes. -/
theorem inner_opD_opD_shift {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (i r p q m : ZMod d) :
    ⟪opD p (C (logicalKet (i + m))), opD q (C (logicalKet (r + m)))⟫_ℂ =
      ⟪opD (p - m) (C (logicalKet i)), opD (q - m) (C (logicalKet r))⟫_ℂ :=
  inner_shift_general hC (fun a => opD a) (fun a => opD a)
    (fun a ψ => opX_comm_of_conj (hw_sym_opD a) ψ)
    (fun a ψ => opX_comm_of_conj (hw_sym_opD a) ψ) i r p q m

/-- Shift invariance of quadratic dit-flip matrix elements for covariant codes. -/
theorem inner_flipOp_flipOp_shift {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (Γ Υ : FlipKind) (i t p q r s m : ZMod d) :
    ⟪flipOp Γ p q (C (logicalKet (i + m))), flipOp Υ r s (C (logicalKet (t + m)))⟫_ℂ =
      ⟪flipOp Γ (p - m) (q - m) (C (logicalKet i)),
        flipOp Υ (r - m) (s - m) (C (logicalKet t))⟫_ℂ := by
  simpa [sub_eq_add_neg] using
    inner_shift_general hC (fun a => flipOp Γ (p + a) (q + a))
      (fun a => flipOp Υ (r + a) (s + a))
      (fun a ψ => by simpa [add_sub_assoc] using flipOp_opX_comm Γ (p + a) (q + a) ψ)
      (fun a ψ => by simpa [add_sub_assoc] using flipOp_opX_comm Υ (r + a) (s + a) ψ)
      i t 0 0 m

/-! ### Section 3: Repaired Theorem 5 (`reduced_kl_conditions`) -/

private theorem inner_flipOp_left {d N : ℕ} [NeZero d] (Γ : FlipKind) (p q : ZMod d)
    (ψ φ : symSpace d N) :
    ⟪flipOp Γ p q ψ, φ⟫_ℂ = ⟪ψ, flipOp Γ p q φ⟫_ℂ := by
  cases Γ with
  | sym => simp only [flipOp_sym]; exact inner_opS_left p q ψ φ
  | antisym => simp only [flipOp_antisym]; exact inner_opA_left p q ψ φ

private theorem inner_flipOp_eq_zero_of_opZ_eig {d N : ℕ} [NeZero d]
    {ψ φ : symSpace d N} {k p q : ZMod d} (Γ : FlipKind)
    (hψ : opZ d N ψ = WeylHeisenberg.rootOfUnity k • ψ)
    (hφ : opZ d N φ = WeylHeisenberg.rootOfUnity k • φ)
    (hpq : p ≠ q) :
    ⟪ψ, flipOp Γ p q φ⟫_ℂ = 0 := by
  have hsum : φ = ∑ u : WeightVec d N, (symBasis d N).repr φ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr φ).symm
  rw [hsum, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : (symBasis d N).repr φ u = 0
  · simp [hu]
  · have hwu : weightedSum u = k :=
      mem_Uset_iff.mp (symSupport_subset_Uset_of_opZ_eig hφ (mem_symSupport_iff.mpr hu))
    rw [map_smul, inner_smul_right]
    suffices h0 : ⟪ψ, flipOp Γ p q (symBasisVec u)⟫_ℂ = 0 by simp [h0]
    have hstep : ∀ {a b : ZMod d} (hab : a ≠ b) (hb : 0 < u.1 b),
        ⟪ψ, symBasisVec (stepWeight u a b hab hb)⟫_ℂ = 0 := fun hab hb => by
      refine opZ_eigenspace_orthogonal hψ (opZ_symBasisVec _) ?_
      rw [weightedSum_stepWeight, hwu]
      intro h; exact hab (sub_eq_zero.mp (by linear_combination -h))
    cases Γ with
    | sym =>
      rw [flipOp_sym, opS_symBasisVec hpq, inner_add_right]
      have h1 : ∀ (P : Prop) [Decidable P] (c : P → ℂ) (v : P → symSpace d N),
          (∀ h, ⟪ψ, v h⟫_ℂ = 0) → ⟪ψ, if h : P then c h • v h else 0⟫_ℂ = 0 := by
        intro P _ c v hv; split_ifs with h
        · rw [inner_smul_right, hv h, mul_zero]
        · exact inner_zero_right ψ
      rw [h1 _ _ _ (hstep hpq), h1 _ _ _ (hstep hpq.symm), add_zero]
    | antisym =>
      rw [flipOp_antisym, opA_symBasisVec hpq, inner_add_right]
      have h1 : ∀ (P : Prop) [Decidable P] (c : P → ℂ) (v : P → symSpace d N),
          (∀ h, ⟪ψ, v h⟫_ℂ = 0) → ⟪ψ, if h : P then c h • v h else 0⟫_ℂ = 0 := by
        intro P _ c v hv; split_ifs with h
        · rw [inner_smul_right, hv h, mul_zero]
        · exact inner_zero_right ψ
      rw [h1 _ _ _ (hstep hpq), h1 _ _ _ (hstep hpq.symm), add_zero]

private theorem zmod_cast_ne_of_lt {d p q : ℕ} (hpq : p < q) (hq : q < d) :
    (p : ZMod d) ≠ (q : ZMod d) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (lt_trans hpq hq), ZMod.val_natCast_of_lt hq] at this
  omega

private theorem im_rootOfUnity_ne_zero_of_odd {d : ℕ} [NeZero d] (hd : Odd d) {a : ZMod d}
    (ha : a ≠ 0) : (WeylHeisenberg.rootOfUnity a).im ≠ 0 := by
  intro him
  have hstar : star (WeylHeisenberg.rootOfUnity a) = WeylHeisenberg.rootOfUnity a := by
    apply Complex.ext <;> simp [him]
  rw [WeylHeisenberg.rootOfUnity_star] at hstar
  have hneg : -a = a := WeylHeisenberg.rootOfUnity_injective hstar
  have h2a : a * (2 : ZMod d) = 0 := by
    have : a + a = 0 := by
      nth_rw 1 [← hneg]
      exact neg_add_cancel a
    simpa [mul_two] using this
  have hunit : IsUnit (2 : ZMod d) :=
    (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hd)
  exact ha (hunit.mul_left_eq_zero.mp h2a)

private theorem kl1_of_condC1 {d N : ℕ} [NeZero d] (hd : Odd d)
    (hN : (N : ZMod d) = 1) {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hC1 : CondC1 C) {p q : ℕ} (hpq : p < q) (hq : q < d)
    (i j : ZMod d) :
    ⟪C (logicalKet i), opS (p : ZMod d) (q : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  by_cases hij : i = j
  · subst hij
    have hZ : opZ d N (C (logicalKet i)) = WeylHeisenberg.rootOfUnity i • C (logicalKet i) := by
      simpa [hN] using opZ_codeWord hC i
    simpa [flipOp_sym] using
      inner_flipOp_eq_zero_of_opZ_eig .sym hZ hZ (zmod_cast_ne_of_lt hpq hq)
  · by_cases hle : q - p ≤ (d - 1) / 2
    · have hshift := inner_opS_shift hC (i - (p : ZMod d)) (j - (p : ZMod d))
        (p : ZMod d) (q : ZMod d) (p : ZMod d)
      simp only [sub_add_cancel, sub_self] at hshift
      rw [hshift, ← Nat.cast_sub (le_of_lt hpq)]
      exact (condC1_iff C).mp hC1 (i - (p : ZMod d)) (j - (p : ZMod d))
        (fun h => hij (sub_left_inj.mp h)) (q - p) (by omega) hle
    · have hshift := inner_opS_shift hC (i - (q : ZMod d)) (j - (q : ZMod d))
        (p : ZMod d) (q : ZMod d) (q : ZMod d)
      simp only [sub_add_cancel, sub_self] at hshift
      rw [hshift, opS_comm]
      have hcast : (p : ZMod d) - (q : ZMod d) = ((d + p - q : ℕ) : ZMod d) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [hcast]
      rcases hd with ⟨m, hdm⟩
      exact (condC1_iff C).mp hC1 (i - (q : ZMod d)) (j - (q : ZMod d))
        (fun h => hij (sub_left_inj.mp h)) (d + p - q) (by omega) (by omega)

private theorem kl2_of_kl1 {d N : ℕ} [NeZero d] (hd : Odd d) (hN : (N : ZMod d) = 1)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC1 : CondC1 C)
    {p q : ℕ} (hpq : p < q) (hq : q < d) (i j : ZMod d) :
    ⟪C (logicalKet i), opA (p : ZMod d) (q : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  have hS := kl1_of_condC1 hd hN hC hC1 hpq hq i j
  have hZ : ∀ k : ZMod d,
      opZ d N (C (logicalKet k)) = WeylHeisenberg.rootOfUnity k • C (logicalKet k) := fun k => by
    simpa [hN] using opZ_codeWord hC k
  have hconj := congrArg
    (fun T : symSpace d N →ₗ[ℂ] symSpace d N => ⟪C (logicalKet i), T (C (logicalKet j))⟫_ℂ)
    (hw_sym_opZ_opS (d := d) (N := N) (p : ZMod d) (q : ZMod d))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right] at hconj
  have hlhs :
      ⟪C (logicalKet i),
        symRepOp (Matrix.quditPhase d)ᴴ (opS (p : ZMod d) (q : ZMod d)
          (opZ d N (C (logicalKet j))))⟫_ℂ = 0 := by
    rw [← inner_symRepOp_left, ← opZ_def, hZ i, hZ j, map_smul, inner_smul_left,
      inner_smul_right, hS, mul_zero, mul_zero]
  rw [hlhs, hS, mul_zero, zero_sub] at hconj
  have hprod0 : ((WeylHeisenberg.rootOfUnity ((q : ZMod d) - (p : ZMod d))).im : ℂ) *
      ⟪C (logicalKet i), opA (p : ZMod d) (q : ZMod d) (C (logicalKet j))⟫_ℂ = 0 :=
    neg_eq_zero.mp hconj.symm
  have hne : ((WeylHeisenberg.rootOfUnity ((q : ZMod d) - (p : ZMod d))).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (im_rootOfUnity_ne_zero_of_odd hd
      (sub_ne_zero.mpr (zmod_cast_ne_of_lt hpq hq).symm))
  exact (mul_eq_zero.mp hprod0).resolve_left hne

private theorem kl3_of_condC3 {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC3 : CondC3 C) (l : ℕ) :
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪C (logicalKet i), opD (l : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := by
  obtain ⟨c, hc⟩ := (condC3_iff C).mp hC3
  refine ⟨c, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    let m : ZMod d := ((d - 2 : ℕ) : ZMod d) - (l : ZMod d)
    have hshift := inner_opD_shift hC i i ((d - 2 : ℕ) : ZMod d) m
    have hsub : ((d - 2 : ℕ) : ZMod d) - m = (l : ZMod d) := by simp [m]
    rw [hsub] at hshift
    rw [← hshift]
    exact hc (i + m)
  · simp only [hij, ↓reduceIte, mul_zero]
    have hZi : opZ d N (C (logicalKet i)) = WeylHeisenberg.rootOfUnity i • C (logicalKet i) := by
      simpa [hN] using opZ_codeWord hC i
    have hZj : opZ d N (opD (l : ZMod d) (C (logicalKet j))) =
        WeylHeisenberg.rootOfUnity j • opD (l : ZMod d) (C (logicalKet j)) := by
      rw [opD_opZ_comm, opZ_codeWord hC j, hN, one_mul, map_smul]
    exact opZ_eigenspace_orthogonal hZi hZj hij

private theorem kl5_of_condC5 {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC5 : CondC5 C)
    (Γ : FlipKind) {p q l : ℕ} (hpq : p < q) (hq : q < d) (hl : l + 1 < d)
    (i j : ZMod d) :
    ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
      opD (l : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [inner_flipOp_left]
    have hZi : opZ d N (C (logicalKet i)) = WeylHeisenberg.rootOfUnity i • C (logicalKet i) := by
      simpa [hN] using opZ_codeWord hC i
    have hZD : opZ d N (opD (l : ZMod d) (C (logicalKet i))) =
        WeylHeisenberg.rootOfUnity i • opD (l : ZMod d) (C (logicalKet i)) := by
      rw [opD_opZ_comm, opZ_codeWord hC i, hN, one_mul, map_smul]
    exact inner_flipOp_eq_zero_of_opZ_eig Γ hZi hZD (zmod_cast_ne_of_lt hpq hq)
  · exact (condC5_iff C).mp hC5 Γ p q l hpq hq hl i j hij

private theorem kl7_of_condC4_le {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC4 : CondC4 C)
    {p q : ℕ} (hpq : p ≤ q) (hq : q + 1 < d) :
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪opD (p : ZMod d) (C (logicalKet i)), opD (q : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := by
  obtain ⟨c, hc⟩ := (condC4_iff C).mp hC4 (d - 2 - q + p) (by omega)
  refine ⟨c, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    let m : ZMod d := ((d - 2 - q : ℕ) : ZMod d)
    have hshift := inner_opD_opD_shift hC i i ((d - 2 - q + p : ℕ) : ZMod d)
      ((d - 2 : ℕ) : ZMod d) m
    have hp_eq : ((d - 2 - q + p : ℕ) : ZMod d) - m = (p : ZMod d) := by simp [m, Nat.cast_add]
    have hq_eq : ((d - 2 : ℕ) : ZMod d) - m = (q : ZMod d) := by
      simp [m, Nat.cast_sub (by omega : q ≤ d - 2)]
    rw [hp_eq, hq_eq] at hshift
    rw [← hshift]
    exact hc (i + m)
  · simp only [hij, ↓reduceIte, mul_zero]
    have hZ : ∀ (r k : ZMod d),
        opZ d N (opD r (C (logicalKet k))) =
          WeylHeisenberg.rootOfUnity k • opD r (C (logicalKet k)) := fun r k => by
      rw [opD_opZ_comm, opZ_codeWord hC k, hN, one_mul, map_smul]
    exact opZ_eigenspace_orthogonal (hZ _ i) (hZ _ j) hij

private theorem kl7_of_condC4 {d N : ℕ} [NeZero d] (hN : (N : ZMod d) = 1)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC4 : CondC4 C)
    {p q : ℕ} (hp : p + 1 < d) (hq : q + 1 < d) :
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪opD (p : ZMod d) (C (logicalKet i)), opD (q : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := by
  rcases le_total p q with hpq | hqp
  · exact kl7_of_condC4_le hN hC hC4 hpq hq
  · obtain ⟨c, hc⟩ := kl7_of_condC4_le hN hC hC4 hqp hp
    refine ⟨star c, fun i j => ?_⟩
    rw [← inner_conj_symm, hc j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- Repaired reduced Knill–Laflamme conditions (`ms.tex:331–340`, `supplement.tex:259–379`):
for odd `d` and `(N : ZMod d) = 1`, conditions `(C1)`–`(C5)` imply `IsQECC C`. -/
theorem reduced_kl_conditions {d N : ℕ} [NeZero d] (hd : Odd d)
    (hN : (N : ZMod d) = 1) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hC1 : CondC1 C) (hC2 : CondC2 C) (hC3 : CondC3 C)
    (hC4 : CondC4 C) (hC5 : CondC5 C) : IsQECC C := by
  rw [isQECC_iff]
  intro E₁ hE₁ E₂ hE₂
  rw [mem_errorBasis_iff] at hE₁ hE₂
  rcases hE₁ with rfl | ⟨p, q, hpq, hq, rfl⟩ | ⟨p, q, hpq, hq, rfl⟩ | ⟨l₁, hl₁, rfl⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, _, rfl⟩
    · exact ⟨1, fun i j => by simp [C.inner_map_map]⟩
    · exact ⟨0, fun i j => by simpa using kl1_of_condC1 hd hN hC hC1 hrs hs i j⟩
    · exact ⟨0, fun i j => by simpa using kl2_of_kl1 hd hN hC hC1 hrs hs i j⟩
    · simpa using kl3_of_condC3 hN hC hC3 l₂
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · exact ⟨0, fun i j => by
        rw [LinearMap.id_apply, inner_opS_left]
        simpa using kl1_of_condC1 hd hN hC hC1 hpq hq i j⟩
    · obtain ⟨c, hc⟩ := (condC2Pair_iff C .sym .sym p q r s).mp
        ((condC2_iff C).mp hC2 .sym .sym p q r s hpq hq hrs hs)
      exact ⟨c, fun i j => by simpa [flipOp_sym] using hc i j⟩
    · obtain ⟨c, hc⟩ := (condC2Pair_iff C .sym .antisym p q r s).mp
        ((condC2_iff C).mp hC2 .sym .antisym p q r s hpq hq hrs hs)
      exact ⟨c, fun i j => by simpa [flipOp_sym, flipOp_antisym] using hc i j⟩
    · exact ⟨0, fun i j => by simpa [flipOp_sym] using kl5_of_condC5 hN hC hC5 .sym hpq hq hl₂ i j⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · exact ⟨0, fun i j => by
        rw [LinearMap.id_apply, inner_opA_left]
        simpa using kl2_of_kl1 hd hN hC hC1 hpq hq i j⟩
    · obtain ⟨c, hc⟩ := (condC2Pair_iff C .antisym .sym p q r s).mp
        ((condC2_iff C).mp hC2 .antisym .sym p q r s hpq hq hrs hs)
      exact ⟨c, fun i j => by simpa [flipOp_sym, flipOp_antisym] using hc i j⟩
    · obtain ⟨c, hc⟩ := (condC2Pair_iff C .antisym .antisym p q r s).mp
        ((condC2_iff C).mp hC2 .antisym .antisym p q r s hpq hq hrs hs)
      exact ⟨c, fun i j => by simpa [flipOp_antisym] using hc i j⟩
    · exact ⟨0, fun i j => by
        simpa [flipOp_antisym] using kl5_of_condC5 hN hC hC5 .antisym hpq hq hl₂ i j⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · obtain ⟨c, hc⟩ := kl3_of_condC3 hN hC hC3 l₁
      exact ⟨c, fun i j => by rw [LinearMap.id_apply, inner_opD_left]; exact hc i j⟩
    · exact ⟨0, fun i j => by
        rw [← inner_conj_symm]
        have h0 := kl5_of_condC5 hN hC hC5 .sym hrs hs hl₁ j i
        simp [flipOp_sym] at h0; simp [h0]⟩
    · exact ⟨0, fun i j => by
        rw [← inner_conj_symm]
        have h0 := kl5_of_condC5 hN hC hC5 .antisym hrs hs hl₁ j i
        simp [flipOp_antisym] at h0; simp [h0]⟩
    · exact kl7_of_condC4 hN hC hC4 hl₁ hl₂

end Papers.arxiv_2410_02407
