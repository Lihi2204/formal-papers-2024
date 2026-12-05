module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Dmitrii Zakharov, "On skew corner-free sets", arXiv:2401.17507v1,
https://arxiv.org/abs/2401.17507v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_17507/README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Affine Hermitian Unital and Point-Tangent Incidence Set over Quadratic Finite Fields

For any prime `p`, let `𝔽_{p²}` be the quadratic finite field `GaloisField p 2` over `ZMod p`,
equipped with the Galois conjugation `a ↦ a ^ p` (`GaloisField.galoisConj`) and the Hermitian norm
`N(a) = a * a ^ p = a ^ (p + 1)` (`GaloisField.hermitianNorm`). This module constructs the affine
Hermitian unital

`Q = {(a, b) ∈ 𝔽_{p²}² : N(a) + N(b) = 1}`,

computes its exact cardinality `|Q| = p³ - p`, constructs at each point `x = (a, b) ∈ Q` the
parameterized tangent `𝔽_{p²}`-line `ℓ_x = {(a + t b̄, b - t ā) : t ∈ 𝔽_{p²}}` of size `p²`
satisfying the Nikodym single-intersection property `ℓ_x ∩ Q = {x}`, and assembles the
point-tangent incidence set `S' = {(x, y) : x ∈ Q, y ∈ ℓ_x}` of size `(p³ - p) p²` together with
its linear transport to `(Fin 4 → ZMod p) × (Fin 4 → ZMod p)`. Both `S'` and its `𝔽_p⁴` transport
are proved to contain no nontrivial skew corners `(x, y), (x, y + d), (x + d, y')` with `d ≠ 0`.

## Main declarations

* `GaloisField.galoisConj`: the involutive Frobenius conjugation `a ↦ a ^ p` on `GaloisField p 2`.
* `GaloisField.hermitianNorm`: the Hermitian norm `N(a) = a * galoisConj a = a ^ (p + 1)` on
  `GaloisField p 2`, agreeing with
  `algebraMap (ZMod p) (GaloisField p 2) (Algebra.norm (ZMod p) a)`.
* `GaloisField.natCard_norm_eq_of_ne_zero`: every nonzero element of `ZMod p` has exactly `p + 1`
  preimages under `Algebra.norm (ZMod p)` in `GaloisField p 2`.
* `GaloisField.hermitianUnital`, `GaloisField.card_hermitianUnital`: the affine Hermitian unital
  `Q ⊆ 𝔽_{p²}²` and its exact cardinality `p ^ 3 - p`.
* `GaloisField.unitalTangentPoint`, `GaloisField.unitalTangentLine`,
  `GaloisField.card_unitalTangentLine`: the tangent `𝔽_{p²}`-line `ℓ_x` of size `p ^ 2` at `x ∈ Q`.
* `GaloisField.mem_unitalTangentLine_and_mem_hermitianUnital_iff`,
  `GaloisField.unitalTangentLine_inter_hermitianUnital`: the Nikodym property `ℓ_x ∩ Q = {x}`.
* `GaloisField.add_sub_mem_unitalTangentLine`: closure of `ℓ_x` under the affine combination
  `x + (z - y)` for `y, z ∈ ℓ_x`.
* `GaloisField.unitalIncidenceSet`, `GaloisField.card_unitalIncidenceSet`,
  `GaloisField.eq_zero_of_skew_corner_unitalIncidenceSet`: the point-tangent incidence set `S'` of
  cardinality `(p ^ 3 - p) * p ^ 2` and its skew corner-free property.
* `GaloisField.galoisFieldTwoProdEquivFinFour`, `GaloisField.unitalFpFourSet`,
  `GaloisField.card_unitalFpFourSet`, `GaloisField.eq_zero_of_skew_corner_unitalFpFourSet`:
  `ZMod p`-linear identification `𝔽_{p²}² ≃ₗ[ZMod p] (Fin 4 → ZMod p)` and the transported skew
  corner-free set in `𝔽_p⁴ × 𝔽_p⁴` of cardinality `(p ^ 3 - p) * p ^ 2`.

## Source correspondence

* Section 2 (lines 159-179, construction underlying `\label{constr}` avoiding `\label{skew}`) of
  Cosmin Pohoata and Dmitrii Zakharov, *On skew corner-free sets*, `arXiv:2401.17507v1`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17507

namespace GaloisField

section GaloisConjAndNorm

variable {p : ℕ} [Fact p.Prime]

/-- The Galois conjugation `a ↦ a ^ p` on the quadratic finite field `GaloisField p 2` over
`ZMod p`. -/
noncomputable def galoisConj (a : GaloisField p 2) : GaloisField p 2 :=
  a ^ p

/-- Unfolding identity for `GaloisField.galoisConj`. -/
theorem galoisConj_def (a : GaloisField p 2) : galoisConj a = a ^ p :=
  rfl

@[simp]
theorem galoisConj_zero : galoisConj (0 : GaloisField p 2) = 0 := by
  rw [galoisConj_def, zero_pow (Fact.out : p.Prime).ne_zero]

@[simp]
theorem galoisConj_one : galoisConj (1 : GaloisField p 2) = 1 := by
  rw [galoisConj_def, one_pow]

@[simp]
theorem galoisConj_add (a b : GaloisField p 2) :
    galoisConj (a + b) = galoisConj a + galoisConj b := by
  rw [galoisConj_def, galoisConj_def, galoisConj_def, add_pow_char]

@[simp]
theorem galoisConj_neg (a : GaloisField p 2) : galoisConj (-a) = -galoisConj a := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← galoisConj_add, neg_add_cancel, galoisConj_zero]

@[simp]
theorem galoisConj_sub (a b : GaloisField p 2) :
    galoisConj (a - b) = galoisConj a - galoisConj b := by
  rw [sub_eq_add_neg, galoisConj_add, galoisConj_neg, ← sub_eq_add_neg]

@[simp]
theorem galoisConj_mul (a b : GaloisField p 2) :
    galoisConj (a * b) = galoisConj a * galoisConj b := by
  rw [galoisConj_def, galoisConj_def, galoisConj_def, mul_pow]

@[simp]
theorem galoisConj_algebraMap (c : ZMod p) :
    galoisConj (algebraMap (ZMod p) (GaloisField p 2) c) =
      algebraMap (ZMod p) (GaloisField p 2) c := by
  rw [galoisConj_def, ← map_pow, ZMod.pow_card]

/-- Galois conjugation on `GaloisField p 2` is an involution. -/
@[simp]
theorem galoisConj_galoisConj (a : GaloisField p 2) : galoisConj (galoisConj a) = a := by
  have : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by decide)]
  rw [galoisConj_def, galoisConj_def, ← pow_mul, ← sq, ← hcard, FiniteField.pow_card]

/-- The Hermitian norm `N(a) = a * galoisConj a` on `GaloisField p 2`. -/
noncomputable def hermitianNorm (a : GaloisField p 2) : GaloisField p 2 :=
  a * galoisConj a

/-- Unfolding identity for `GaloisField.hermitianNorm`. -/
theorem hermitianNorm_def (a : GaloisField p 2) : hermitianNorm a = a * galoisConj a :=
  rfl

/-- The Hermitian norm on `GaloisField p 2` equals the `(p + 1)`-st power `a ^ (p + 1)`. -/
theorem hermitianNorm_eq_pow (a : GaloisField p 2) : hermitianNorm a = a ^ (p + 1) := by
  rw [hermitianNorm_def, galoisConj_def, pow_succ']

/-- The Hermitian norm on `GaloisField p 2` agrees with the `ZMod p`-algebra norm embedded back
into `GaloisField p 2`. -/
theorem hermitianNorm_eq_algebraMap_norm (a : GaloisField p 2) :
    hermitianNorm a = algebraMap (ZMod p) (GaloisField p 2) (Algebra.norm (ZMod p) a) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hsub : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    zify [hp.le, hp1]
    ring
  have hdiv : (p ^ 2 - 1) / (p - 1) = p + 1 := by
    rw [hsub, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp)]
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card p 2 (by decide), Nat.card_zmod, hdiv,
    ← hermitianNorm_eq_pow]

@[simp]
theorem hermitianNorm_zero : hermitianNorm (0 : GaloisField p 2) = 0 := by
  rw [hermitianNorm_def, zero_mul]

@[simp]
theorem hermitianNorm_one : hermitianNorm (1 : GaloisField p 2) = 1 := by
  rw [hermitianNorm_def, galoisConj_one, mul_one]

@[simp]
theorem hermitianNorm_mul (a b : GaloisField p 2) :
    hermitianNorm (a * b) = hermitianNorm a * hermitianNorm b := by
  simp only [hermitianNorm_def, galoisConj_mul]
  ring

@[simp]
theorem hermitianNorm_neg (a : GaloisField p 2) : hermitianNorm (-a) = hermitianNorm a := by
  rw [hermitianNorm_def, galoisConj_neg, neg_mul_neg, ← hermitianNorm_def]

@[simp]
theorem galoisConj_hermitianNorm (a : GaloisField p 2) :
    galoisConj (hermitianNorm a) = hermitianNorm a := by
  rw [hermitianNorm_def, galoisConj_mul, galoisConj_galoisConj, mul_comm]

@[simp]
theorem hermitianNorm_eq_zero_iff {a : GaloisField p 2} : hermitianNorm a = 0 ↔ a = 0 := by
  rw [hermitianNorm_eq_pow, pow_eq_zero_iff (Nat.succ_ne_zero p)]

private lemma natCard_norm_eq_zero :
    Nat.card {a : GaloisField p 2 // Algebra.norm (ZMod p) a = 0} = 1 := by
  have huniq : Unique {a : GaloisField p 2 // Algebra.norm (ZMod p) a = 0} :=
    { default := ⟨0, Algebra.norm_zero⟩
      uniq := fun ⟨a, ha⟩ ↦ Subtype.ext (Algebra.norm_eq_zero_iff.mp ha) }
  exact Nat.card_unique

/-- Every nonzero element `u : ZMod p` has exactly `p + 1` elements `a : GaloisField p 2` of
`ZMod p`-norm `u`. -/
theorem natCard_norm_eq_of_ne_zero {u : ZMod p} (hu : u ≠ 0) :
    Nat.card {a : GaloisField p 2 // Algebra.norm (ZMod p) a = u} = p + 1 := by
  let f : (GaloisField p 2)ˣ →* (ZMod p)ˣ :=
    Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2))
  have hf_surj : Function.Surjective f :=
    FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p 2)
  obtain ⟨x₀, hx₀⟩ := hf_surj (Units.mk0 u hu)
  let e : f.ker ≃ {a : GaloisField p 2 // Algebra.norm (ZMod p) a = u} :=
    { toFun := fun k ↦
        ⟨((x₀ * k.1 : (GaloisField p 2)ˣ) : GaloisField p 2), by
          have hk : f (x₀ * k.1) = Units.mk0 u hu := by
            rw [map_mul, hx₀, k.2, mul_one]
          exact congr_arg Units.val hk⟩
      invFun := fun y ↦
        have hy0 : y.1 ≠ 0 := by
          intro hy_eq
          exact hu (by rw [← y.2, hy_eq, Algebra.norm_zero])
        ⟨x₀⁻¹ * Units.mk0 y.1 hy0, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx₀]
          have hfy : f (Units.mk0 y.1 hy0) = Units.mk0 u hu := Units.ext y.2
          rw [hfy, inv_mul_cancel]⟩
      left_inv := fun k ↦ by
        ext
        simp
      right_inv := fun y ↦ by
        ext
        simp }
  rw [Nat.card_congr e.symm]
  have hquot : f.ker.index = p - 1 := by
    rw [Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
      Nat.card_units, Nat.card_zmod]
  have hmul : Nat.card f.ker * (p - 1) = (p + 1) * (p - 1) := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hsub : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      zify [hp.le, hp1]
      ring
    calc Nat.card f.ker * (p - 1)
      _ = Nat.card f.ker * f.ker.index := by rw [hquot]
      _ = Nat.card (GaloisField p 2)ˣ := Subgroup.card_mul_index f.ker
      _ = (p + 1) * (p - 1) := by
        rw [Nat.card_units, GaloisField.card p 2 (by decide), hsub]
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hmul

end GaloisConjAndNorm

section HermitianUnital

/-- The affine Hermitian unital `Q = {(a, b) ∈ (GaloisField p 2)² : N(a) + N(b) = 1}`. -/
noncomputable def hermitianUnital (p : ℕ) [Fact p.Prime] :
    Finset (GaloisField p 2 × GaloisField p 2) :=
  (Set.toFinite {x : GaloisField p 2 × GaloisField p 2 |
    hermitianNorm x.1 + hermitianNorm x.2 = 1}).toFinset

/-- Unfolding identity for `GaloisField.hermitianUnital`. -/
theorem hermitianUnital_def (p : ℕ) [Fact p.Prime] :
    hermitianUnital p =
      (Set.toFinite {x : GaloisField p 2 × GaloisField p 2 |
        hermitianNorm x.1 + hermitianNorm x.2 = 1}).toFinset :=
  rfl

@[simp, grind =]
theorem mem_hermitianUnital {p : ℕ} [Fact p.Prime] {x : GaloisField p 2 × GaloisField p 2} :
    x ∈ hermitianUnital p ↔ hermitianNorm x.1 + hermitianNorm x.2 = 1 := by
  simp [hermitianUnital_def]

/-- The point `(1, 0)` belongs to `hermitianUnital p` for every prime `p`. -/
theorem one_zero_mem_hermitianUnital (p : ℕ) [Fact p.Prime] :
    ((1 : GaloisField p 2), (0 : GaloisField p 2)) ∈ hermitianUnital p := by
  simp

/-- The affine Hermitian unital `hermitianUnital p` is nonempty for every prime `p`. -/
theorem nonempty_hermitianUnital (p : ℕ) [Fact p.Prime] : (hermitianUnital p).Nonempty :=
  ⟨(1, 0), one_zero_mem_hermitianUnital p⟩

private lemma mem_hermitianUnital_iff_norm {p : ℕ} [Fact p.Prime]
    {x : GaloisField p 2 × GaloisField p 2} :
    x ∈ hermitianUnital p ↔ Algebra.norm (ZMod p) x.1 + Algebra.norm (ZMod p) x.2 = 1 := by
  rw [mem_hermitianUnital, hermitianNorm_eq_algebraMap_norm, hermitianNorm_eq_algebraMap_norm,
    ← map_add, ← map_one (algebraMap (ZMod p) (GaloisField p 2)),
    (algebraMap (ZMod p) (GaloisField p 2)).injective.eq_iff]

/-- The affine Hermitian unital in `(GaloisField p 2) × (GaloisField p 2)` has exact cardinality
`p ^ 3 - p`. -/
theorem card_hermitianUnital (p : ℕ) [Fact p.Prime] :
    (hermitianUnital p).card = p ^ 3 - p := by
  let fiber (u : ZMod p) := {a : GaloisField p 2 // Algebra.norm (ZMod p) a = u}
  let e : {x : GaloisField p 2 × GaloisField p 2 // x ∈ hermitianUnital p} ≃
      Σ u : ZMod p, fiber u × fiber (1 - u) :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_hermitianUnital_iff_norm).trans
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨Algebra.norm (ZMod p) x.1, ⟨x.1, rfl⟩, ⟨x.2, eq_sub_of_add_eq' hx⟩⟩
        invFun := fun ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨(a, b), by rw [ha, hb, add_sub_cancel]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, ha⟩, ⟨_, _⟩⟩ ↦ by subst ha; rfl }
  have hcard_coe : (hermitianUnital p).card =
      Nat.card {x : GaloisField p 2 × GaloisField p 2 // x ∈ hermitianUnital p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_coe, Nat.card_congr e, Nat.card_sigma]
  simp_rw [Nat.card_prod]
  let rest : Finset (ZMod p) := (Finset.univ.erase (1 : ZMod p)).erase 0
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have huniv : (Finset.univ : Finset (ZMod p)) = insert 0 (insert 1 rest) := by
    ext u
    simp only [rest, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, ne_eq, true_iff]
    tauto
  have h0_not_mem : (0 : ZMod p) ∉ insert (1 : ZMod p) rest := by
    simp [rest, h01]
  have h1_not_mem : (1 : ZMod p) ∉ rest := by
    simp [rest]
  rw [huniv, Finset.sum_insert h0_not_mem, Finset.sum_insert h1_not_mem]
  have h_at_0 : Nat.card (fiber 0) * Nat.card (fiber (1 - 0)) = p + 1 := by
    rw [sub_zero, natCard_norm_eq_zero, natCard_norm_eq_of_ne_zero one_ne_zero, one_mul]
  have h_at_1 : Nat.card (fiber 1) * Nat.card (fiber (1 - 1)) = p + 1 := by
    rw [sub_self, natCard_norm_eq_of_ne_zero one_ne_zero, natCard_norm_eq_zero, mul_one]
  have h_rest_sum : ∑ u ∈ rest, Nat.card (fiber u) * Nat.card (fiber (1 - u)) =
      (p - 2) * ((p + 1) * (p + 1)) := by
    have hcongr : ∀ u ∈ rest,
        Nat.card (fiber u) * Nat.card (fiber (1 - u)) = (p + 1) * (p + 1) := by
      intro u hu
      simp only [rest, Finset.mem_erase] at hu
      have hu0 : u ≠ 0 := hu.1
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.1.symm
      rw [natCard_norm_eq_of_ne_zero hu0, natCard_norm_eq_of_ne_zero h1u]
    have hcard_rest : rest.card = p - 2 := by
      have h0_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 1 :=
        Finset.mem_erase.mpr ⟨h01, Finset.mem_univ 0⟩
      rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ 1),
        Finset.card_univ, ZMod.card, Nat.sub_sub]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hcard_rest]
  rw [h_at_0, h_at_1, h_rest_sum]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_le : p ≤ p ^ 3 := by
    calc p = p * 1 := (mul_one p).symm
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_left p (Nat.one_le_pow 2 p (by omega))
      _ = p ^ 3 := by ring
  zify [hp2, hp_le]
  ring

end HermitianUnital

section TangentLines

variable {p : ℕ} [Fact p.Prime]

/-- Parameterization `t ↦ (a + t * galoisConj b, b - t * galoisConj a)` of the tangent line at
`x = (a, b)` in `(GaloisField p 2) × (GaloisField p 2)`. -/
noncomputable def unitalTangentPoint (x : GaloisField p 2 × GaloisField p 2)
    (t : GaloisField p 2) : GaloisField p 2 × GaloisField p 2 :=
  (x.1 + t * galoisConj x.2, x.2 - t * galoisConj x.1)

/-- Unfolding identity for `GaloisField.unitalTangentPoint`. -/
theorem unitalTangentPoint_def (x : GaloisField p 2 × GaloisField p 2) (t : GaloisField p 2) :
    unitalTangentPoint x t = (x.1 + t * galoisConj x.2, x.2 - t * galoisConj x.1) :=
  rfl

@[simp]
theorem unitalTangentPoint_fst (x : GaloisField p 2 × GaloisField p 2) (t : GaloisField p 2) :
    (unitalTangentPoint x t).1 = x.1 + t * galoisConj x.2 :=
  rfl

@[simp]
theorem unitalTangentPoint_snd (x : GaloisField p 2 × GaloisField p 2) (t : GaloisField p 2) :
    (unitalTangentPoint x t).2 = x.2 - t * galoisConj x.1 :=
  rfl

@[simp]
theorem unitalTangentPoint_zero (x : GaloisField p 2 × GaloisField p 2) :
    unitalTangentPoint x 0 = x := by
  ext <;> simp

/-- The tangent `𝔽_{p²}`-line `ℓ_x = {(a + t * galoisConj b, b - t * galoisConj a) : t ∈ 𝔽_{p²}}`
at `x = (a, b)`. -/
noncomputable def unitalTangentLine (x : GaloisField p 2 × GaloisField p 2) :
    Finset (GaloisField p 2 × GaloisField p 2) :=
  (Set.toFinite (Set.range (unitalTangentPoint x))).toFinset

/-- Unfolding identity for `GaloisField.unitalTangentLine`. -/
theorem unitalTangentLine_def (x : GaloisField p 2 × GaloisField p 2) :
    unitalTangentLine x = (Set.toFinite (Set.range (unitalTangentPoint x))).toFinset :=
  rfl

@[simp, grind =]
theorem mem_unitalTangentLine {x y : GaloisField p 2 × GaloisField p 2} :
    y ∈ unitalTangentLine x ↔ ∃ t : GaloisField p 2, unitalTangentPoint x t = y := by
  simp [unitalTangentLine_def]

/-- Every basepoint `x` belongs to its own tangent line `unitalTangentLine x`. -/
theorem self_mem_unitalTangentLine (x : GaloisField p 2 × GaloisField p 2) :
    x ∈ unitalTangentLine x :=
  mem_unitalTangentLine.mpr ⟨0, unitalTangentPoint_zero x⟩

/-- Algebraic norm identity along `unitalTangentPoint x`: the sum of the Hermitian norms of the
coordinates of `unitalTangentPoint x t` factors as `(1 + N(t)) * (N(x.1) + N(x.2))`. -/
theorem hermitianNorm_unitalTangentPoint (x : GaloisField p 2 × GaloisField p 2)
    (t : GaloisField p 2) :
    hermitianNorm (unitalTangentPoint x t).1 + hermitianNorm (unitalTangentPoint x t).2 =
      (1 + hermitianNorm t) * (hermitianNorm x.1 + hermitianNorm x.2) := by
  simp only [unitalTangentPoint_fst, unitalTangentPoint_snd, hermitianNorm_def, galoisConj_add,
    galoisConj_sub, galoisConj_mul, galoisConj_galoisConj]
  ring

/-- For `x ∈ hermitianUnital p`, the sum of the Hermitian norms of the coordinates of
`unitalTangentPoint x t` equals `1 + hermitianNorm t`. -/
theorem hermitianNorm_unitalTangentPoint_of_mem {x : GaloisField p 2 × GaloisField p 2}
    (hx : x ∈ hermitianUnital p) (t : GaloisField p 2) :
    hermitianNorm (unitalTangentPoint x t).1 + hermitianNorm (unitalTangentPoint x t).2 =
      1 + hermitianNorm t := by
  rw [hermitianNorm_unitalTangentPoint, mem_hermitianUnital.mp hx, mul_one]

/-- When `x ∈ hermitianUnital p`, the tangent line parameterization `unitalTangentPoint x` is
injective. -/
theorem unitalTangentPoint_injective {x : GaloisField p 2 × GaloisField p 2}
    (hx : x ∈ hermitianUnital p) : Function.Injective (unitalTangentPoint x) := by
  intro t₁ t₂ h
  have h1 : (t₁ - t₂) * galoisConj x.2 = 0 := by
    have hfst := congr_arg Prod.fst h
    simp only [unitalTangentPoint_fst] at hfst
    linear_combination hfst
  have h2 : (t₁ - t₂) * galoisConj x.1 = 0 := by
    have hsnd := congr_arg Prod.snd h
    simp only [unitalTangentPoint_snd] at hsnd
    linear_combination -hsnd
  have hx_norm : x.1 * galoisConj x.1 + x.2 * galoisConj x.2 = 1 := by
    simpa only [mem_hermitianUnital, hermitianNorm_def] using hx
  have hdiff : t₁ - t₂ = 0 := by
    calc t₁ - t₂ = (t₁ - t₂) * 1 := (mul_one _).symm
      _ = (t₁ - t₂) * (x.1 * galoisConj x.1 + x.2 * galoisConj x.2) := by rw [hx_norm]
      _ = ((t₁ - t₂) * galoisConj x.1) * x.1 + ((t₁ - t₂) * galoisConj x.2) * x.2 := by ring
      _ = 0 := by rw [h1, h2, zero_mul, zero_mul, add_zero]
  exact sub_eq_zero.mp hdiff

/-- Every tangent line at a point `x ∈ hermitianUnital p` has exact cardinality `p ^ 2`. -/
theorem card_unitalTangentLine {x : GaloisField p 2 × GaloisField p 2}
    (hx : x ∈ hermitianUnital p) : (unitalTangentLine x).card = p ^ 2 := by
  have hcard : (unitalTangentLine x).card =
      Nat.card {y : GaloisField p 2 × GaloisField p 2 // y ∈ unitalTangentLine x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  let e : GaloisField p 2 ≃ {y : GaloisField p 2 × GaloisField p 2 // y ∈ unitalTangentLine x} :=
    (Equiv.ofInjective (unitalTangentPoint x) (unitalTangentPoint_injective hx)).trans
      (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset _).symm)
  rw [hcard, Nat.card_congr e.symm, GaloisField.card p 2 (by decide)]

/-- Nikodym single-intersection property: for `x ∈ hermitianUnital p`, a point `y` lies on both the
tangent line `unitalTangentLine x` and `hermitianUnital p` if and only if `y = x`. -/
theorem mem_unitalTangentLine_and_mem_hermitianUnital_iff
    {x y : GaloisField p 2 × GaloisField p 2} (hx : x ∈ hermitianUnital p) :
    y ∈ unitalTangentLine x ∧ y ∈ hermitianUnital p ↔ y = x := by
  refine ⟨fun ⟨hy_line, hy_unital⟩ ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := mem_unitalTangentLine.mp hy_line
    have ht1 : 1 + hermitianNorm t = 1 := by
      rw [← hermitianNorm_unitalTangentPoint_of_mem hx t, mem_hermitianUnital.mp hy_unital]
    have ht_norm : hermitianNorm t = 0 := by linear_combination ht1
    have ht0 : t = 0 := hermitianNorm_eq_zero_iff.mp ht_norm
    rw [ht0, unitalTangentPoint_zero]
  · rintro rfl
    exact ⟨self_mem_unitalTangentLine y, hx⟩

/-- Set-theoretic Nikodym intersection formula: for `x ∈ hermitianUnital p`, the intersection of
`unitalTangentLine x` and `hermitianUnital p` is the singleton `{x}`. -/
theorem unitalTangentLine_inter_hermitianUnital
    [DecidableEq (GaloisField p 2 × GaloisField p 2)]
    {x : GaloisField p 2 × GaloisField p 2} (hx : x ∈ hermitianUnital p) :
    unitalTangentLine x ∩ hermitianUnital p = {x} := by
  ext y
  rw [Finset.mem_inter, Finset.mem_singleton, mem_unitalTangentLine_and_mem_hermitianUnital_iff hx]

/-- Affine combination closure of tangent lines: if `y` and `z` lie on `unitalTangentLine x`, then
`x + (z - y)` also lies on `unitalTangentLine x`. -/
theorem add_sub_mem_unitalTangentLine {x y z : GaloisField p 2 × GaloisField p 2}
    (hy : y ∈ unitalTangentLine x) (hz : z ∈ unitalTangentLine x) :
    x + (z - y) ∈ unitalTangentLine x := by
  obtain ⟨t₁, rfl⟩ := mem_unitalTangentLine.mp hy
  obtain ⟨t₂, rfl⟩ := mem_unitalTangentLine.mp hz
  refine mem_unitalTangentLine.mpr ⟨t₂ - t₁, ?_⟩
  ext <;> simp <;> ring

end TangentLines

section IncidenceAndTransport

/-- The point-tangent incidence set
`S' = {(x, y) ∈ (GaloisField p 2)² × (GaloisField p 2)² : x ∈ Q ∧ y ∈ ℓ_x}`. -/
noncomputable def unitalIncidenceSet (p : ℕ) [Fact p.Prime] :
    Finset ((GaloisField p 2 × GaloisField p 2) × (GaloisField p 2 × GaloisField p 2)) :=
  (Set.toFinite
    {xy : (GaloisField p 2 × GaloisField p 2) × (GaloisField p 2 × GaloisField p 2) |
      xy.1 ∈ hermitianUnital p ∧ xy.2 ∈ unitalTangentLine xy.1}).toFinset

/-- Unfolding identity for `GaloisField.unitalIncidenceSet`. -/
theorem unitalIncidenceSet_def (p : ℕ) [Fact p.Prime] :
    unitalIncidenceSet p =
      (Set.toFinite
        {xy : (GaloisField p 2 × GaloisField p 2) × (GaloisField p 2 × GaloisField p 2) |
          xy.1 ∈ hermitianUnital p ∧ xy.2 ∈ unitalTangentLine xy.1}).toFinset :=
  rfl

@[simp, grind =]
theorem mem_unitalIncidenceSet {p : ℕ} [Fact p.Prime]
    {xy : (GaloisField p 2 × GaloisField p 2) × (GaloisField p 2 × GaloisField p 2)} :
    xy ∈ unitalIncidenceSet p ↔ xy.1 ∈ hermitianUnital p ∧ xy.2 ∈ unitalTangentLine xy.1 := by
  simp [unitalIncidenceSet_def]

/-- Exact cardinality of the point-tangent incidence set:
`|S'| = (p ^ 3 - p) * p ^ 2`. -/
theorem card_unitalIncidenceSet (p : ℕ) [Fact p.Prime] :
    (unitalIncidenceSet p).card = (p ^ 3 - p) * p ^ 2 := by
  have heq : unitalIncidenceSet p =
      ((hermitianUnital p).sigma unitalTangentLine).map
        (Equiv.sigmaEquivProd _ _).toEmbedding := by
    ext ⟨x, y⟩
    simp
  rw [heq, Finset.card_map, Finset.card_sigma,
    Finset.sum_congr rfl fun x hx ↦ card_unitalTangentLine hx,
    Finset.sum_const, smul_eq_mul, card_hermitianUnital]

/-- Skew corner-freeness of `unitalIncidenceSet p`: if `(x, y)`, `(x, y + d)`, and `(x + d, y')`
all belong to `unitalIncidenceSet p`, then `d = 0`. -/
theorem eq_zero_of_skew_corner_unitalIncidenceSet {p : ℕ} [Fact p.Prime]
    {x y y' d : GaloisField p 2 × GaloisField p 2}
    (h1 : (x, y) ∈ unitalIncidenceSet p)
    (h2 : (x, y + d) ∈ unitalIncidenceSet p)
    (h3 : (x + d, y') ∈ unitalIncidenceSet p) : d = 0 := by
  obtain ⟨hx, hy⟩ := mem_unitalIncidenceSet.mp h1
  have hyd : y + d ∈ unitalTangentLine x := (mem_unitalIncidenceSet.mp h2).2
  have hxd_unital : x + d ∈ hermitianUnital p := (mem_unitalIncidenceSet.mp h3).1
  have hxd_line : x + d ∈ unitalTangentLine x := by
    simpa only [add_sub_cancel_left] using add_sub_mem_unitalTangentLine hy hyd
  have hxd_eq : x + d = x :=
    (mem_unitalTangentLine_and_mem_hermitianUnital_iff hx).mp ⟨hxd_line, hxd_unital⟩
  exact add_left_cancel (hxd_eq.trans (add_zero x).symm)

/-- `ZMod p`-linear equivalence identifying `GaloisField p 2 × GaloisField p 2` with the
four-dimensional vector space `Fin 4 → ZMod p`. -/
noncomputable def galoisFieldTwoProdEquivFinFour (p : ℕ) [Fact p.Prime] :
    (GaloisField p 2 × GaloisField p 2) ≃ₗ[ZMod p] (Fin 4 → ZMod p) :=
  LinearEquiv.ofFinrankEq (GaloisField p 2 × GaloisField p 2) (Fin 4 → ZMod p) <| by
    rw [Module.finrank_prod, GaloisField.finrank p (by decide), Module.finrank_fin_fun]

/-- The point-tangent incidence set transported along `galoisFieldTwoProdEquivFinFour p` to a
subset of `(Fin 4 → ZMod p) × (Fin 4 → ZMod p)`. -/
noncomputable def unitalFpFourSet (p : ℕ) [Fact p.Prime] :
    Finset ((Fin 4 → ZMod p) × (Fin 4 → ZMod p)) :=
  (unitalIncidenceSet p).map
    ((galoisFieldTwoProdEquivFinFour p).prodCongr
      (galoisFieldTwoProdEquivFinFour p)).toEquiv.toEmbedding

/-- Unfolding identity for `GaloisField.unitalFpFourSet`. -/
theorem unitalFpFourSet_def (p : ℕ) [Fact p.Prime] :
    unitalFpFourSet p =
      (unitalIncidenceSet p).map
        ((galoisFieldTwoProdEquivFinFour p).prodCongr
          (galoisFieldTwoProdEquivFinFour p)).toEquiv.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_unitalFpFourSet {p : ℕ} [Fact p.Prime]
    {xy : (Fin 4 → ZMod p) × (Fin 4 → ZMod p)} :
    xy ∈ unitalFpFourSet p ↔
      ((galoisFieldTwoProdEquivFinFour p).symm xy.1,
        (galoisFieldTwoProdEquivFinFour p).symm xy.2) ∈ unitalIncidenceSet p := by
  rcases xy with ⟨x, y⟩
  simp only [unitalFpFourSet_def, Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩
    simpa using huv
  · intro hab
    exact ⟨(_, _), hab, (galoisFieldTwoProdEquivFinFour p).apply_symm_apply x,
      (galoisFieldTwoProdEquivFinFour p).apply_symm_apply y⟩

/-- The transported incidence set `unitalFpFourSet p` in `(Fin 4 → ZMod p) × (Fin 4 → ZMod p)`
has exact cardinality `(p ^ 3 - p) * p ^ 2`. -/
theorem card_unitalFpFourSet (p : ℕ) [Fact p.Prime] :
    (unitalFpFourSet p).card = (p ^ 3 - p) * p ^ 2 := by
  rw [unitalFpFourSet_def, Finset.card_map, card_unitalIncidenceSet]

/-- The transported incidence set `unitalFpFourSet p` is nonempty for every prime `p`. -/
theorem nonempty_unitalFpFourSet (p : ℕ) [Fact p.Prime] : (unitalFpFourSet p).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [card_unitalFpFourSet]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp3 : p < p ^ 3 := by
    calc p = p * 1 := (mul_one p).symm
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
      _ = p ^ 3 := by ring
  exact Nat.mul_pos (Nat.sub_pos_of_lt hp3) (pow_pos (by omega) 2)

/-- Skew corner-freeness of `unitalFpFourSet p` in `(Fin 4 → ZMod p) × (Fin 4 → ZMod p)`: if
`(x, y)`, `(x, y + d)`, and `(x + d, y')` all belong to `unitalFpFourSet p`, then `d = 0`. -/
theorem eq_zero_of_skew_corner_unitalFpFourSet {p : ℕ} [Fact p.Prime]
    {x y y' d : Fin 4 → ZMod p}
    (h1 : (x, y) ∈ unitalFpFourSet p)
    (h2 : (x, y + d) ∈ unitalFpFourSet p)
    (h3 : (x + d, y') ∈ unitalFpFourSet p) : d = 0 := by
  let e := (galoisFieldTwoProdEquivFinFour p).symm
  have h1' : (e x, e y) ∈ unitalIncidenceSet p := mem_unitalFpFourSet.mp h1
  have h2' : (e x, e y + e d) ∈ unitalIncidenceSet p := by
    simpa only [e, map_add] using mem_unitalFpFourSet.mp h2
  have h3' : (e x + e d, e y') ∈ unitalIncidenceSet p := by
    simpa only [e, map_add] using mem_unitalFpFourSet.mp h3
  exact e.map_eq_zero_iff.mp (eq_zero_of_skew_corner_unitalIncidenceSet h1' h2' h3')

/-- Concrete cardinality benchmark at `p = 2`: `(unitalFpFourSet 2).card = 24`. -/
theorem card_unitalFpFourSet_two : (unitalFpFourSet 2).card = 24 := by
  rw [card_unitalFpFourSet]
  rfl

/-- Concrete cardinality benchmark at `p = 3`: `(unitalFpFourSet 3).card = 216`. -/
theorem card_unitalFpFourSet_three : (unitalFpFourSet 3).card = 216 := by
  rw [card_unitalFpFourSet]
  rfl

end IncidenceAndTransport

end GaloisField

end Papers.arxiv_2401_17507
