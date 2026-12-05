module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16887.Presentations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cyclic and Dihedral Cotranslation Examples (Section 3.1)

Formalization of the cyclic and dihedral cotranslation constructions from Section 3.1 of
Néstor Jara and Emir Molina, *Generalized nonautonomous dynamics through groupoid morphisms*
(`arXiv:2406.16887`): general `C_n` cotranslations, Example 3.16 (`C_3` on `ℝ`), Example 3.17
(multi-rotational cotranslations on `ℝ^d`), Example 3.18 (disjoint cotranslations on
`∐_{i=1}^n S¹`), the five-relation dihedral criterion for `D_{2n}`, and the cyclic-shift repaired
Examples 3.19 and 3.20.
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Set Topology TopologicalSpace

/-! ### 1. Cyclic groups `C_n`, Example 3.16, multi-rotational & disjoint cotranslations -/

/-- Periodic `ℤ`-indexed extension of an `n`-tuple `f : Fin n → M` via `k ↦ f (k mod n)`. -/
def cyclicSeq {n : ℕ} [NeZero n] {M : Type*} (f : Fin n → M) (k : ℤ) : M :=
  f ⟨k.natMod n, Int.natMod_lt (NeZero.ne n)⟩

private theorem natMod_add_nat {n : ℕ} [NeZero n] (t : ℤ) (m : ℕ) :
    (t + (m : ℤ)).natMod n = (t.natMod n + m) % n := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 (x : ℤ) : (x.natMod n : ℤ) = x % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_mod, Nat.cast_add, h1]
  rw [Int.add_emod]
  simp

private theorem natMod_natCast_eq {n : ℕ} (k : ℕ) : (k : ℤ).natMod n = k % n := by
  rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]

private theorem cyclicSeq_add_nat {n : ℕ} [NeZero n] {M : Type*} (f : Fin n → M) (t : ℤ) (m : ℕ) :
    cyclicSeq f (t + m) = f ⟨((t.natMod n) + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  simp only [cyclicSeq]
  congr 1
  ext
  exact natMod_add_nat t m

private theorem prodForward_cyclicSeq_natMod {n : ℕ} [NeZero n] {M : Type*} [Monoid M]
    (f : Fin n → M) (t : ℤ) (m : ℕ) :
    prodForward (cyclicSeq f) t m = prodForward (cyclicSeq f) (t.natMod n) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prodForward_succ, prodForward_succ, ih]
    congr 1
    rw [cyclicSeq_add_nat, cyclicSeq_add_nat]
    congr 2
    rw [natMod_natCast_eq, Nat.mod_eq_of_lt (Int.natMod_lt (NeZero.ne n))]

private theorem prodForward_cyclicSeq_eq_list {n : ℕ} [NeZero n] {M : Type*} [Monoid M]
    (f : Fin n → M) (k : ℕ) :
    prodForward (cyclicSeq f) 0 k =
      ((List.range k).map fun j ↦ f ⟨j % n, Nat.mod_lt _ (NeZero.pos n)⟩).reverse.prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prodForward_succ, ih, List.range_succ, List.map_append, List.reverse_append,
      List.prod_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one, zero_add, cyclicSeq, natMod_natCast_eq]

private theorem prodForward_cyclicSeq_period {n : ℕ} [NeZero n] {M : Type*} [Group M]
    (f : Fin n → M) (hf : (List.ofFn f).reverse.prod = 1) (t : ℤ) :
    prodForward (cyclicSeq f) t n = 1 := by
  rw [prodForward_cyclicSeq_natMod]
  have hzero : prodForward (cyclicSeq f) 0 n = 1 := by
    rw [prodForward_cyclicSeq_eq_list]
    rwa [show ((List.range n).map fun j ↦ f ⟨j % n, Nat.mod_lt _ (NeZero.pos n)⟩) =
        List.ofFn f from List.ext_getElem (by simp) fun i hi1 _ ↦ by
      simp only [List.length_map, List.length_range] at hi1
      simp [Nat.mod_eq_of_lt hi1]]
  generalize t.natMod n = r
  induction r with
  | zero => exact hzero
  | succ r ih =>
    have hper : cyclicSeq f ((r : ℤ) + n) = cyclicSeq f r := by
      simp only [cyclicSeq]
      congr 1
      apply Fin.ext
      dsimp only
      rw [natMod_add_nat, Nat.add_mod_right, Nat.mod_eq_of_lt (Int.natMod_lt (NeZero.ne n))]
    have hstep : prodForward (cyclicSeq f) ((r : ℤ) + 1) n * cyclicSeq f r =
        cyclicSeq f ((r : ℤ) + n) * prodForward (cyclicSeq f) r n := by
      rw [← prodForward_succ_left, ← prodForward_succ]
    rw [ih, hper, mul_one] at hstep
    exact mul_right_cancel (hstep.trans (one_mul _).symm)

private theorem prodForward_cyclicSeq_mul_period {n : ℕ} [NeZero n] {M : Type*} [Group M]
    (f : Fin n → M) (hf : (List.ofFn f).reverse.prod = 1) (t : ℤ) (q : ℕ) :
    prodForward (cyclicSeq f) t (n * q) = 1 := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, prodForward_add, ih (t + ↑n), one_mul, prodForward_cyclicSeq_period f hf]

/-- Cyclic group `C_n = Multiplicative (ZMod n)` cotranslation generated by an `n`-tuple
`f : Fin n → M` (Section 3.1, line 470). -/
def cyclicCotranslationOfTuple {n : ℕ} [NeZero n] {M : Type*} [Monoid M] (f : Fin n → M) :
    Multiplicative (ZMod n) → Multiplicative (ZMod n) → M := fun g h ↦
  prodForward (cyclicSeq f) ((Multiplicative.toAdd g).val : ℤ) (Multiplicative.toAdd h).val

@[simp]
theorem cyclicCotranslationOfTuple_step {n : ℕ} [NeZero n] [Fact (1 < n)]
    {M : Type*} [Monoid M] (f : Fin n → M) (k : ZMod n) :
    cyclicCotranslationOfTuple f (Multiplicative.ofAdd k) (Multiplicative.ofAdd 1) =
      f ⟨k.val, ZMod.val_lt k⟩ := by
  simp only [cyclicCotranslationOfTuple, toAdd_ofAdd, ZMod.val_one n, prodForward_succ,
    prodForward_zero, mul_one, cyclicSeq]
  apply congrArg f
  ext
  dsimp only
  rw [natMod_add_nat, natMod_natCast_eq, Nat.add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (ZMod.val_lt k)]

theorem isCotranslation_cyclicCotranslationOfTuple {n : ℕ} [NeZero n] {M : Type*} [Group M]
    (f : Fin n → M) (hf : (List.ofFn f).reverse.prod = 1) :
    IsCotranslation (cyclicCotranslationOfTuple f) := by
  intro g h k
  simp only [cyclicCotranslationOfTuple, toAdd_mul]
  set a := Multiplicative.toAdd g
  set b := Multiplicative.toAdd h
  set c := Multiplicative.toAdd k
  have hval : (c + b).val + n * ((c.val + b.val) / n) = c.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (c.val + b.val) n
  have h1 : prodForward (cyclicSeq f) (a.val : ℤ) ((c + b).val + n * ((c.val + b.val) / n)) =
      prodForward (cyclicSeq f) (a.val : ℤ) ((c + b).val) := by
    rw [Nat.add_comm, prodForward_add, prodForward_cyclicSeq_mul_period f hf, one_mul]
  rw [← h1, hval, prodForward_add]
  congr 1
  rw [prodForward_cyclicSeq_natMod]
  have hnat : ((a.val : ℤ) + (b.val : ℤ)).natMod n = (b + a).val := by
    rw [natMod_add_nat, natMod_natCast_eq, Nat.mod_add_mod, ZMod.val_add, add_comm b.val a.val]
  rw [congrArg Nat.cast hnat]

theorem cyclicCotranslation_eq_monoidHom_iff {n : ℕ} [NeZero n]
    {M : Type*} [Group M] (f : Fin n → M) (hf : (List.ofFn f).reverse.prod = 1) :
    (∃ γ : Multiplicative (ZMod n) →* M,
      cyclicCotranslationOfTuple f = cotranslationOfMonoidHom γ) ↔
      ∀ i j : Fin n, f i = f j := by
  by_cases hn : n = 1
  · subst hn
    have hf0 : f 0 = 1 := by simpa using hf
    refine ⟨fun _ i j ↦ by rw [Subsingleton.elim i j], fun _ ↦ ⟨1, ?_⟩⟩
    ext g h
    have hg : g = 1 := Subsingleton.elim g 1
    have hh : h = 1 := Subsingleton.elim h 1
    subst hg hh
    simp [cotranslation_one_right (isCotranslation_cyclicCotranslationOfTuple f hf)]
  · have : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn)⟩
    constructor
    · rintro ⟨γ, hγ⟩ i j
      have hstep (u : Fin n) : f u = γ (Multiplicative.ofAdd 1) := by
        have hu : cyclicCotranslationOfTuple f (Multiplicative.ofAdd (u : ZMod n))
            (Multiplicative.ofAdd 1) = γ (Multiplicative.ofAdd 1) := by rw [hγ]; rfl
        rw [cyclicCotranslationOfTuple_step] at hu
        convert hu using 2
        ext
        exact (ZMod.val_natCast_of_lt u.isLt).symm
      exact (hstep i).trans (hstep j).symm
    · intro hall
      let c := f ⟨0, NeZero.pos n⟩
      have hc_eq : ∀ i : Fin n, f i = c := fun i ↦ hall i ⟨0, NeZero.pos n⟩
      have hpow : c ^ n = 1 := by
        rwa [show (List.ofFn f).reverse = List.replicate n c from
          List.ext_getElem (by simp) (by simp [hc_eq]), List.prod_replicate] at hf
      let γ : Multiplicative (ZMod n) →* M :=
        { toFun := fun g ↦ c ^ (Multiplicative.toAdd g).val
          map_one' := by simp
          map_mul' := fun g h ↦ by
            simp only [toAdd_mul, ZMod.val_add]
            rw [← pow_add]
            have hdiv := Nat.mod_add_div
              ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) n
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, mul_one] }
      refine ⟨γ, ?_⟩
      ext g h
      change prodForward (cyclicSeq f) ((Multiplicative.toAdd g).val : ℤ)
        (Multiplicative.toAdd h).val = c ^ (Multiplicative.toAdd h).val
      generalize (Multiplicative.toAdd h).val = m
      induction m with
      | zero => simp
      | succ m ih => rw [prodForward_succ, ih, pow_succ', cyclicSeq, hc_eq]

/-! #### Example 3.16 (`C_3` on `ℝ`, lines 520–533) -/

/-- Translation homeomorphism `x ↦ x + 1` on `ℝ` in Example 3.16. -/
def ex315HomeoF : ℝ ≃ₜ ℝ := Homeomorph.addRight (1 : ℝ)

/-- Scaling homeomorphism `x ↦ 2 * x` on `ℝ` in Example 3.16. -/
noncomputable def ex315HomeoG : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero

/-- Closing homeomorphism `(ex315HomeoF.trans ex315HomeoG).symm` (`x ↦ x / 2 - 1`) in
Example 3.16. -/
noncomputable def ex315HomeoH2 : ℝ ≃ₜ ℝ := (ex315HomeoF.trans ex315HomeoG).symm

@[simp] theorem ex315HomeoF_apply (x : ℝ) : ex315HomeoF x = x + 1 := rfl
@[simp] theorem ex315HomeoG_apply (x : ℝ) : ex315HomeoG x = 2 * x := rfl
@[simp] theorem ex315HomeoH2_apply (x : ℝ) : ex315HomeoH2 x = x / 2 - 1 := by
  apply (ex315HomeoF.trans ex315HomeoG).injective
  simp [ex315HomeoH2, Homeomorph.trans_apply]
  ring

/-- Three-element homeomorphism tuple `(f, g, f⁻¹ ∘ g⁻¹)` defining the `C_3` cotranslation of
Example 3.16. -/
noncomputable def ex315Tuple : Fin 3 → (ℝ ≃ₜ ℝ)
  | ⟨0, _⟩ => ex315HomeoF
  | ⟨1, _⟩ => ex315HomeoG
  | ⟨2, _⟩ => ex315HomeoH2

theorem ex315_tuple_prod : (List.ofFn ex315Tuple).reverse.prod = 1 := by
  rw [Homeomorph.ext_iff]
  intro x
  simp [ex315Tuple, List.ofFn_succ, Homeomorph.mul_apply]

/-- Non-abelian `C_3` cotranslation on `ℝ` from Example 3.16. -/
noncomputable def ex315Cotranslation :
    Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → (ℝ ≃ₜ ℝ) :=
  cyclicCotranslationOfTuple ex315Tuple

theorem isCotranslation_ex315 : IsCotranslation ex315Cotranslation :=
  isCotranslation_cyclicCotranslationOfTuple _ ex315_tuple_prod

theorem ex315_table (x : ℝ) :
    ex315Cotranslation (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0) x = x ∧
    ex315Cotranslation (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0) x = x ∧
    ex315Cotranslation (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 0) x = x ∧
    ex315Cotranslation (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) x = x + 1 ∧
    ex315Cotranslation (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) x = 2 * x ∧
    ex315Cotranslation (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) x = x / 2 - 1 ∧
    ex315Cotranslation (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 2) x = 2 * x + 2 ∧
    ex315Cotranslation (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) x = x - 1 ∧
    ex315Cotranslation (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2) x = x / 2 := by
  have : Fact (1 < 3) := ⟨by decide⟩
  set Z := ex315Cotranslation
  have hZ : IsCotranslation Z := isCotranslation_ex315
  have hZ0 (k : ZMod 3) : Z (Multiplicative.ofAdd k) (Multiplicative.ofAdd 0) x = x := by
    rw [ofAdd_zero, cotranslation_one_right hZ, Homeomorph.one_apply]
  have hs0 : Z (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) = ex315HomeoF :=
    cyclicCotranslationOfTuple_step _ 0
  have hs1 : Z (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = ex315HomeoG :=
    cyclicCotranslationOfTuple_step _ 1
  have hs2 : Z (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) = ex315HomeoH2 :=
    cyclicCotranslationOfTuple_step _ 2
  have h2 : Multiplicative.ofAdd (2 : ZMod 3) =
      Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := rfl
  refine ⟨hZ0 0, hZ0 1, hZ0 2, by rw [hs0]; rfl, by rw [hs1]; rfl,
    by rw [hs2]; exact ex315HomeoH2_apply x, ?_, ?_, ?_⟩
  · rw [h2, hZ, ← ofAdd_add, show (1 : ZMod 3) + 0 = 1 by decide, hs1, hs0,
      Homeomorph.mul_apply, ex315HomeoG_apply, ex315HomeoF_apply]
    ring
  · rw [h2, hZ, ← ofAdd_add, show (1 : ZMod 3) + 1 = 2 by decide, hs2, hs1,
      Homeomorph.mul_apply, ex315HomeoH2_apply, ex315HomeoG_apply]
    ring
  · rw [h2, hZ, ← ofAdd_add, show (1 : ZMod 3) + 1 = 2 by decide,
      show Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 0 from
        by rw [← ofAdd_add]; rfl, hs0, hs2, Homeomorph.mul_apply, ex315HomeoF_apply,
      ex315HomeoH2_apply]
    ring

theorem monoidHom_zmod3_homeoReal_eq_one (γ : Multiplicative (ZMod 3) →* (ℝ ≃ₜ ℝ)) : γ = 1 := by
  set φ : ℝ ≃ₜ ℝ := γ (Multiplicative.ofAdd (1 : ZMod 3))
  have hφ3 : ∀ x : ℝ, φ (φ (φ x)) = x := fun x ↦ by
    have hpow : φ ^ 3 = 1 := by
      rw [← map_pow, ← ofAdd_nsmul, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide, ofAdd_zero, map_one]
    exact DFunLike.congr_fun (by rw [← sq, ← pow_succ', hpow] : φ * (φ * φ) = 1) x
  have hmono : StrictMono φ := by
    rcases φ.continuous.strictMono_of_inj φ.injective with hsm | hsa
    · exact hsm
    · exfalso
      have hsa3 : StrictAnti (fun x ↦ φ (φ (φ x))) := fun _ _ h ↦ hsa (hsa.comp hsa h)
      have hlt := hsa3 (zero_lt_one : (0 : ℝ) < 1)
      dsimp only at hlt
      rw [hφ3, hφ3] at hlt
      linarith
  have hφ1 : φ = 1 := by
    ext x
    rcases lt_trichotomy x (φ x) with hlt | heq | hgt
    · have h2 := hmono hlt; have h3 := hmono h2; rw [hφ3] at h3; linarith
    · exact heq.symm
    · have h2 := hmono hgt; have h3 := hmono h2; rw [hφ3] at h3; linarith
  rw [DFunLike.ext_iff]
  intro g
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, g = Multiplicative.ofAdd ((k : ℕ) : ZMod 3) :=
    ⟨⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩, by rw [ZMod.natCast_zmod_val]; rfl⟩
  rw [hk]
  fin_cases k
  · simp [map_one]
  · exact hφ1
  · change γ (Multiplicative.ofAdd (1 + 1)) = 1
    rw [ofAdd_add, map_mul, show γ (Multiplicative.ofAdd 1) = φ from rfl, hφ1, mul_one]

/-! #### Example 3.17 (Multi-rotational cotranslations, lines 559–570) -/

/-- Linear rotation by angle `r` in the 2-plane spanned by orthonormal vectors `u, v` inside
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def planeRotationLinear {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x + ((Real.cos r - 1) * inner ℝ u x - Real.sin r * inner ℝ v x) • u +
    (Real.sin r * inner ℝ u x + (Real.cos r - 1) * inner ℝ v x) • v
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [inner_smul_right, RingHom.id_apply]; module

private theorem planeRotationLinear_comp {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotationLinear u v r₁ (planeRotationLinear u v r₂ x) =
      planeRotationLinear u v (r₁ + r₂) x := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  simp only [planeRotationLinear, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
    inner_smul_right, huu, hvv, huv, hvu, mul_one, mul_zero, add_zero]
  rw [Real.cos_add, Real.sin_add]
  module

/-- Planar rotation homeomorphism of `EuclideanSpace ℝ (Fin d)` around the orthogonal complement
of `span{u, v}` by angle `r`. -/
noncomputable def planeRotationHomeo {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (r : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := planeRotationLinear u v r
  invFun := planeRotationLinear u v (-r)
  left_inv x := by
    rw [planeRotationLinear_comp hu hv huv, neg_add_cancel]
    simp [planeRotationLinear]
  right_inv x := by
    rw [planeRotationLinear_comp hu hv huv, add_neg_cancel]
    simp [planeRotationLinear]
  continuous_toFun := (planeRotationLinear u v r).toContinuousLinearMap.continuous
  continuous_invFun := (planeRotationLinear u v (-r)).toContinuousLinearMap.continuous

theorem planeRotationHomeo_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (r₁ r₂ : ℝ) :
    planeRotationHomeo hu hv huv (r₁ + r₂) =
      planeRotationHomeo hu hv huv r₁ * planeRotationHomeo hu hv huv r₂ := by
  rw [Homeomorph.ext_iff]
  intro x
  exact (planeRotationLinear_comp hu hv huv r₁ r₂ x).symm

theorem planeRotationHomeo_two_pi_mul_int {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (m : ℤ) :
    planeRotationHomeo hu hv huv (2 * Real.pi * m) = 1 := by
  have hcos : Real.cos (2 * Real.pi * m) = 1 := by
    rw [mul_comm (2 * Real.pi), Real.cos_int_mul_two_pi]
  have hsin : Real.sin (2 * Real.pi * m) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  rw [Homeomorph.ext_iff]
  intro x
  simp [planeRotationHomeo, planeRotationLinear, hcos, hsin]

theorem planeRotationHomeo_comm {d : ℕ} {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : ‖u₁‖ = 1) (hv₁ : ‖v₁‖ = 1) (huv₁ : inner ℝ u₁ v₁ = 0)
    (hu₂ : ‖u₂‖ = 1) (hv₂ : ‖v₂‖ = 1) (huv₂ : inner ℝ u₂ v₂ = 0)
    (hu1u2 : inner ℝ u₁ u₂ = 0) (hu1v2 : inner ℝ u₁ v₂ = 0)
    (hv1u2 : inner ℝ v₁ u₂ = 0) (hv1v2 : inner ℝ v₁ v₂ = 0) (r₁ r₂ : ℝ) :
    planeRotationHomeo hu₁ hv₁ huv₁ r₁ * planeRotationHomeo hu₂ hv₂ huv₂ r₂ =
      planeRotationHomeo hu₂ hv₂ huv₂ r₂ * planeRotationHomeo hu₁ hv₁ huv₁ r₁ := by
  have hc {a b : EuclideanSpace ℝ (Fin d)} (h : inner ℝ a b = 0) : inner ℝ b a = 0 := by
    rwa [real_inner_comm]
  rw [Homeomorph.ext_iff]
  intro x
  change planeRotationLinear u₁ v₁ r₁ (planeRotationLinear u₂ v₂ r₂ x) =
    planeRotationLinear u₂ v₂ r₂ (planeRotationLinear u₁ v₁ r₁ x)
  simp only [planeRotationLinear, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
    inner_smul_right, hu1u2, hu1v2, hv1u2, hv1v2, hc hu1u2, hc hu1v2, hc hv1u2, hc hv1v2,
    mul_zero, add_zero]
  module

private theorem list_prod_perm_of_comm {M : Type*} [Monoid M] {L₁ L₂ : List M}
    (hp : L₁.Perm L₂) (hcomm : ∀ x ∈ L₁, ∀ y ∈ L₁, Commute x y) : L₁.prod = L₂.prod := by
  induction hp with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.prod_cons]
    congr 1
    exact ih fun a ha b hb ↦ hcomm a (by simp [ha]) b (by simp [hb])
  | swap _ _ _ =>
    simp only [List.prod_cons, ← mul_assoc]
    congr 1
    exact (hcomm _ (by simp) _ (by simp)).eq
  | trans hp1 _ ih1 ih2 =>
    rw [ih1 hcomm, ih2 fun a ha b hb ↦ hcomm a (hp1.mem_iff.mpr ha) b (hp1.mem_iff.mpr hb)]

/-- Multi-rotational cotranslation on `C_n` indexed by commuting angle families `θ i` and finite
angle subsets `R i` via a bijection `e : Fin n ≃ Σ i : Fin k, R i` (Example 3.17). -/
noncomputable def multiRotationalCotranslation {n k : ℕ} [NeZero n] {M : Type*} [Group M]
    (θ : Fin k → ℝ → M) (R : Fin k → Finset ℝ) (e : Fin n ≃ Σ i : Fin k, R i) :
    Multiplicative (ZMod n) → Multiplicative (ZMod n) → M :=
  cyclicCotranslationOfTuple fun j ↦ θ (e j).1 (e j).2.1

theorem isCotranslation_multiRotationalCotranslation {n k : ℕ} [NeZero n] {M : Type*} [Group M]
    (θ : Fin k → ℝ → M) (hadd : ∀ i r₁ r₂, θ i (r₁ + r₂) = θ i r₁ * θ i r₂)
    (hzero : ∀ i, θ i 0 = 1) (hper : ∀ i (m : ℤ), θ i (2 * Real.pi * m) = 1)
    (hcomm : ∀ i₁ i₂ r₁ r₂, θ i₁ r₁ * θ i₂ r₂ = θ i₂ r₂ * θ i₁ r₁)
    (R : Fin k → Finset ℝ) (hsum : ∀ i, ∃ m : ℤ, ∑ r ∈ R i, r = 2 * Real.pi * m)
    (e : Fin n ≃ Σ i : Fin k, R i) : IsCotranslation (multiRotationalCotranslation θ R e) := by
  apply isCotranslation_cyclicCotranslationOfTuple
  let f : Fin n → M := fun j ↦ θ (e j).1 (e j).2.1
  have hfcomm : ∀ x ∈ (List.ofFn f).reverse, ∀ y ∈ (List.ofFn f).reverse, Commute x y := by
    rintro _ hx _ hy
    rw [List.mem_reverse, List.mem_ofFn] at hx hy
    rcases hx with ⟨_, rfl⟩
    rcases hy with ⟨_, rfl⟩
    exact hcomm _ _ _ _
  let L_idx : List (Σ i : Fin k, R i) := (List.finRange k).flatMap fun i ↦
    (R i).attach.toList.map fun r ↦ ⟨i, r⟩
  have hidx_perm : (List.ofFn e).reverse.Perm L_idx := by
    refine List.Perm.trans (List.reverse_perm _) ((List.perm_ext_iff_of_nodup
      (List.nodup_ofFn.mpr e.injective) (List.nodup_flatMap.mpr ⟨fun i _ ↦
        (Finset.nodup_toList _).map fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2,
        (List.nodup_finRange k).imp fun {i j} hij p h1 h2 ↦ by
          simp only [List.mem_map] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, h⟩
          exact hij (Sigma.mk.inj_iff.mp h).1.symm⟩)).mpr fun p ↦ ?_)
    simp only [List.mem_ofFn, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, Finset.mem_toList, Finset.mem_attach]
    exact ⟨fun _ ↦ ⟨p.1, p.2, rfl⟩, fun _ ↦ ⟨e.symm p, e.apply_symm_apply p⟩⟩
  have hperm : (List.ofFn f).reverse.Perm (L_idx.map fun p ↦ θ p.1 p.2.1) := by
    rw [show List.ofFn f = (List.ofFn e).map fun p ↦ θ p.1 p.2.1 from
      List.ext_getElem (by simp) (fun _ _ _ ↦ by simp [f]), ← List.map_reverse]
    exact hidx_perm.map _
  have hL_perm (ks : List (Fin k)) :
      (ks.flatMap fun i ↦ (R i).attach.toList.map fun r ↦ θ i r.1).Perm
        (ks.flatMap fun i ↦ (R i).toList.map (θ i)) := by
    induction ks with
    | nil => exact .nil
    | cons i ks ih =>
      simp only [List.flatMap_cons]
      refine List.Perm.append ?_ ih
      have hatt : ((R i).attach.toList.map Subtype.val).Perm (R i).toList :=
        (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map fun _ _ h ↦ Subtype.ext h)
          (Finset.nodup_toList _)).mpr fun x ↦ by simp
      rw [show ((R i).attach.toList.map fun r : R i ↦ θ i r.1) =
        ((R i).attach.toList.map Subtype.val).map (θ i) by rw [List.map_map]; rfl]
      exact hatt.map (θ i)
  have hL_eq : L_idx.map (fun p ↦ θ p.1 p.2.1) =
      (List.finRange k).flatMap fun i ↦ (R i).attach.toList.map fun r ↦ θ i r.1 := by
    simp only [L_idx, List.map_flatMap, Function.comp_def, List.map_map]
  rw [list_prod_perm_of_comm (hperm.trans (hL_eq ▸ hL_perm (List.finRange k))) hfcomm]
  have hflat (ks : List (Fin k)) : (ks.flatMap fun i ↦ (R i).toList.map (θ i)).prod = 1 := by
    induction ks with
    | nil => simp
    | cons i ks ih =>
      rw [List.flatMap_cons, List.prod_append, ih, mul_one]
      have hlist_eq (rs : List ℝ) : ((rs.map (θ i)).prod) = θ i rs.sum := by
        induction rs with
        | nil => simp [hzero]
        | cons r rs ih2 => simp [hadd, ih2]
      rw [hlist_eq]
      obtain ⟨m, hm⟩ := hsum i
      rw [Finset.sum_toList, hm, hper]
  exact hflat (List.finRange k)

/-- Multi-rotational cotranslation on `EuclideanSpace ℝ (Fin d)` realized via `planeRotationHomeo`
in 2-planes spanned by orthonormal pairs `(u i, v i)` (Example 3.17). -/
noncomputable def euclideanMultiRotationalCotranslation {d k n : ℕ} [NeZero n]
    {u v : Fin k → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (huv : ∀ i, inner ℝ (u i) (v i) = 0)
    (R : Fin k → Finset ℝ) (e : Fin n ≃ Σ i : Fin k, R i) :
    Multiplicative (ZMod n) → Multiplicative (ZMod n) →
      (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) :=
  multiRotationalCotranslation (fun i r ↦ planeRotationHomeo (hu i) (hv i) (huv i) r) R e

/-- Whenever the 2-planes `span{u i, v i}` are pairwise orthogonal and each angle set `R i` sums
to an integer multiple of `2π`, `euclideanMultiRotationalCotranslation` defines a cotranslation of
`C_n` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isCotranslation_euclideanMultiRotationalCotranslation {d k n : ℕ} [NeZero n]
    {u v : Fin k → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (huv : ∀ i, inner ℝ (u i) (v i) = 0)
    (horth : ∀ {i j : Fin k}, i ≠ j →
      inner ℝ (u i) (u j) = 0 ∧ inner ℝ (u i) (v j) = 0 ∧
      inner ℝ (v i) (u j) = 0 ∧ inner ℝ (v i) (v j) = 0)
    (R : Fin k → Finset ℝ) (hsum : ∀ i, ∃ m : ℤ, ∑ r ∈ R i, r = 2 * Real.pi * m)
    (e : Fin n ≃ Σ i : Fin k, R i) :
    IsCotranslation (euclideanMultiRotationalCotranslation hu hv huv R e) := by
  refine isCotranslation_multiRotationalCotranslation
    (fun i r ↦ planeRotationHomeo (hu i) (hv i) (huv i) r)
    (fun i r₁ r₂ ↦ planeRotationHomeo_add (hu i) (hv i) (huv i) r₁ r₂)
    (fun i ↦ by simpa using planeRotationHomeo_two_pi_mul_int (hu i) (hv i) (huv i) 0)
    (fun i m ↦ planeRotationHomeo_two_pi_mul_int (hu i) (hv i) (huv i) m)
    (fun i₁ i₂ r₁ r₂ ↦ ?_) R hsum e
  by_cases hij : i₁ = i₂
  · subst hij
    rw [← planeRotationHomeo_add, ← planeRotationHomeo_add, add_comm r₁ r₂]
  · obtain ⟨h1, h2, h3, h4⟩ := horth hij
    exact planeRotationHomeo_comm (hu i₁) (hv i₁) (huv i₁) (hu i₂) (hv i₂) (huv i₂)
      h1 h2 h3 h4 r₁ r₂

/-- First orthonormal vector family `(e₀, e₂)` in `EuclideanSpace ℝ (Fin 4)` for Example 3.17. -/
noncomputable def ex316U : Fin 2 → EuclideanSpace ℝ (Fin 4)
  | 0 => EuclideanSpace.basisFun (Fin 4) ℝ 0
  | 1 => EuclideanSpace.basisFun (Fin 4) ℝ 2

/-- Second orthonormal vector family `(e₁, e₃)` in `EuclideanSpace ℝ (Fin 4)` for Example 3.17. -/
noncomputable def ex316V : Fin 2 → EuclideanSpace ℝ (Fin 4)
  | 0 => EuclideanSpace.basisFun (Fin 4) ℝ 1
  | 1 => EuclideanSpace.basisFun (Fin 4) ℝ 3

/-- Angle finsets `{2π}` and `{π / 2, 3π / 2}` for Example 3.17 in `ℝ⁴`. -/
noncomputable def ex316R : Fin 2 → Finset ℝ
  | 0 => {2 * Real.pi}
  | 1 => {Real.pi / 2, 3 * Real.pi / 2}

theorem ex316U_norm (i : Fin 2) : ‖ex316U i‖ = 1 := by
  fin_cases i <;> exact (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 _

theorem ex316V_norm (i : Fin 2) : ‖ex316V i‖ = 1 := by
  fin_cases i <;> exact (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 _

private theorem ex316_inner (i j : Fin 4) (hij : i ≠ j) :
    inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) = 0 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.2 hij

theorem ex316UV_orth (i : Fin 2) : inner ℝ (ex316U i) (ex316V i) = 0 := by
  fin_cases i
  · exact ex316_inner 0 1 (by decide)
  · exact ex316_inner 2 3 (by decide)

/-- Index bijection `Fin 3 ≃ Σ i : Fin 2, ex316R i` for `ex316EuclideanFourCotranslation`. -/
noncomputable def ex316IdxEquiv : Fin 3 ≃ Σ i : Fin 2, ex316R i where
  toFun
    | 0 => ⟨0, ⟨2 * Real.pi, by simp [ex316R]⟩⟩
    | 1 => ⟨1, ⟨Real.pi / 2, by simp [ex316R]⟩⟩
    | 2 => ⟨1, ⟨3 * Real.pi / 2, by simp [ex316R]⟩⟩
  invFun p := if p.1 = 0 then 0 else if p.2.1 = Real.pi / 2 then 1 else 2
  left_inv k := by
    have hne : 3 * Real.pi / 2 ≠ Real.pi / 2 := by linarith [Real.pi_pos]
    fin_cases k <;> simp [hne]
  right_inv := fun ⟨i, r, hr⟩ ↦ by
    fin_cases i
    · simp only [ex316R, Finset.mem_singleton] at hr
      subst hr
      rfl
    · simp only [ex316R, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · simp
      · have hne : 3 * Real.pi / 2 ≠ Real.pi / 2 := by linarith [Real.pi_pos]
        simp [hne]

/-- Concrete `C_3` multi-rotational cotranslation on `EuclideanSpace ℝ (Fin 4)` using the
orthogonal coordinate 2-planes `span{e₀, e₁}` and `span{e₂, e₃}` with `R₀ = {2π}` and
`R₁ = {π / 2, 3π / 2}`. -/
noncomputable def ex316EuclideanFourCotranslation :
    Multiplicative (ZMod 3) → Multiplicative (ZMod 3) →
      (EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4)) :=
  euclideanMultiRotationalCotranslation ex316U_norm ex316V_norm ex316UV_orth ex316R ex316IdxEquiv

theorem isCotranslation_ex316EuclideanFour :
    IsCotranslation ex316EuclideanFourCotranslation := by
  refine isCotranslation_euclideanMultiRotationalCotranslation ex316U_norm ex316V_norm
    ex316UV_orth ?_ ex316R ?_ ex316IdxEquiv
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨ex316_inner 0 2 (by decide), ex316_inner 0 3 (by decide),
        ex316_inner 1 2 (by decide), ex316_inner 1 3 (by decide)⟩
    · exact ⟨ex316_inner 2 0 (by decide), ex316_inner 2 1 (by decide),
        ex316_inner 3 0 (by decide), ex316_inner 3 1 (by decide)⟩
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · exact ⟨1, by simp [ex316R]⟩
    · refine ⟨1, ?_⟩
      have hne : Real.pi / 2 ≠ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
      simp [ex316R, Finset.sum_pair hne]
      ring

/-! #### Fiber-conditional homeomorphisms & Example 3.18 (Disjoint cotranslations of `C_{3n}`) -/

theorem fiberHomeo_continuous {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (P : ι → Prop) [DecidablePred P] (φ : X ≃ₜ X) :
    Continuous (fun p : X × ι ↦ if P p.2 then (φ p.1, p.2) else p) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases h : P p.2
  · exact ((φ.continuous.continuousAt.comp continuousAt_fst).prodMk
      continuousAt_snd).congr_of_eventuallyEq (by
        filter_upwards [(continuous_snd.isOpen_preimage {k | P k} (isOpen_discrete _)).mem_nhds h]
          with q hq
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hq
        simp [hq])
  · exact continuousAt_id.congr_of_eventuallyEq (by
      filter_upwards [(continuous_snd.isOpen_preimage {k | ¬ P k} (isOpen_discrete _)).mem_nhds h]
        with q hq
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hq
      simp [hq])

/-- Homeomorphism of `X × ι` applying `φ : X ≃ₜ X` on fibers satisfying `P` and identity elsewhere.
-/
def fiberHomeo {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace X]
    (P : ι → Prop) [DecidablePred P] (φ : X ≃ₜ X) : (X × ι) ≃ₜ (X × ι) where
  toFun p := if P p.2 then (φ p.1, p.2) else p
  invFun p := if P p.2 then (φ.symm p.1, p.2) else p
  left_inv p := by dsimp only; split_ifs <;> simp
  right_inv p := by dsimp only; split_ifs <;> simp
  continuous_toFun := fiberHomeo_continuous P φ
  continuous_invFun := fiberHomeo_continuous P φ.symm

@[simp]
theorem fiberHomeo_apply {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (P : ι → Prop) [DecidablePred P] (φ : X ≃ₜ X) (p : X × ι) :
    fiberHomeo P φ p = if P p.2 then (φ p.1, p.2) else p := rfl

theorem fiberHomeo_one {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (P : ι → Prop) [DecidablePred P] : fiberHomeo P (1 : X ≃ₜ X) = 1 := by
  ext p <;> simp

theorem fiberHomeo_mul {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (P : ι → Prop) [DecidablePred P] (φ ψ : X ≃ₜ X) :
    fiberHomeo P (φ * ψ) = fiberHomeo P φ * fiberHomeo P ψ := by
  ext p <;> simp <;> split_ifs <;> rfl

theorem prodForward_fiberHomeo {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (P : ι → Prop) [DecidablePred P] (A : ℤ → (X ≃ₜ X)) (m : ℕ) :
    prodForward (fun t ↦ fiberHomeo P (A t)) 0 m = fiberHomeo P (prodForward A 0 m) := by
  induction m with
  | zero => simp [fiberHomeo_one]
  | succ m ih => rw [prodForward_succ, prodForward_succ, ih, ← fiberHomeo_mul]

/-- Circle homeomorphism acting only on the `i`-th copy of `S¹` inside `S¹ × Fin n`. -/
noncomputable def embedSliceHomeo {n : ℕ} (i : Fin n)
    (φ : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi)) :
    (AddCircle (2 * Real.pi) × Fin n) ≃ₜ (AddCircle (2 * Real.pi) × Fin n) :=
  fiberHomeo (fun j : Fin n ↦ j = i) φ

/-- Disjoint cotranslation of `C_{3n}` on `S¹ × Fin n` assembled from `n` triples on `S¹`
(Example 3.18). -/
noncomputable def disjointCyclicCotranslation {n : ℕ} [NeZero n]
    (f : Fin n → Fin 3 → (AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi))) :
    Multiplicative (ZMod (3 * n)) → Multiplicative (ZMod (3 * n)) →
      ((AddCircle (2 * Real.pi) × Fin n) ≃ₜ (AddCircle (2 * Real.pi) × Fin n)) :=
  cyclicCotranslationOfTuple fun m ↦
    embedSliceHomeo ⟨m.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
      (f ⟨m.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨m.val % 3, Nat.mod_lt _ (by omega)⟩)

theorem isCotranslation_disjointCyclicCotranslation {n : ℕ} [NeZero n]
    (f : Fin n → Fin 3 → (AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi)))
    (hf : ∀ i : Fin n, (List.ofFn (f i)).reverse.prod = 1) :
    IsCotranslation (disjointCyclicCotranslation f) := by
  apply isCotranslation_cyclicCotranslationOfTuple
  let g : Fin (3 * n) → (AddCircle (2 * Real.pi) × Fin n) ≃ₜ (AddCircle (2 * Real.pi) × Fin n) :=
    fun m ↦ embedSliceHomeo ⟨m.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
      (f ⟨m.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨m.val % 3, Nat.mod_lt _ (by omega)⟩)
  have hblock (k : ℕ) (hk : k ≤ n) : ((List.range (3 * k)).map fun m ↦
      if hm : m < 3 * n then g ⟨m, hm⟩ else 1).reverse.prod = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, List.range_add, List.map_append,
        List.reverse_append, List.prod_append, ih (Nat.le_of_succ_le hk), mul_one]
      have hlt (r : ℕ) (hr : r < 3) : 3 * k + r < 3 * n := by omega
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
        hlt 0 (by omega), hlt 1 (by omega), hlt 2 (by omega), ↓reduceDIte, g, embedSliceHomeo,
        show (3 * k + 0) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
        show (3 * k + 2) / 3 = k by omega, show (3 * k + 0) % 3 = 0 by omega,
        show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 2) % 3 = 2 by omega, ← fiberHomeo_mul]
      have hfk := hf ⟨k, by omega⟩
      simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one] at hfk
      change fiberHomeo (fun j : Fin n ↦ j = ⟨k, by omega⟩)
        (f ⟨k, by omega⟩ (Fin.succ (Fin.succ 0)) *
          (f ⟨k, by omega⟩ (Fin.succ 0) * f ⟨k, by omega⟩ 0)) = 1
      rw [hfk, fiberHomeo_one]
  rw [show List.ofFn g = (List.range (3 * n)).map fun m ↦ if hm : m < 3 * n then g ⟨m, hm⟩ else 1
    from List.ext_getElem (by simp) (fun i hi1 _ ↦ by
      simp only [List.length_ofFn] at hi1; simp [hi1])]
  exact hblock n (le_refl n)

/-- Homeomorphism of `Σ k : ι, X k` applying `φ : X i ≃ₜ X i` on the `i`-th summand and the
identity on all other summands (disjoint union topology). -/
def sigmaFiberHomeo {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] (i : ι) (φ : X i ≃ₜ X i) :
    (Σ k : ι, X k) ≃ₜ (Σ k : ι, X k) where
  toFun p := if h : p.1 = i then Sigma.mk i (φ (h ▸ p.2)) else p
  invFun p := if h : p.1 = i then Sigma.mk i (φ.symm (h ▸ p.2)) else p
  left_inv := fun ⟨k, x⟩ ↦ by
    by_cases h : k = i
    · subst h
      dsimp only
      rw [dite_eq_left rfl, dite_eq_left rfl]
      simp
    · dsimp only
      rw [dite_eq_right h, dite_eq_right h]
  right_inv := fun ⟨k, x⟩ ↦ by
    by_cases h : k = i
    · subst h
      dsimp only
      rw [dite_eq_left rfl, dite_eq_left rfl]
      simp
    · dsimp only
      rw [dite_eq_right h, dite_eq_right h]
  continuous_toFun := by
    rw [continuous_sigma_iff]
    intro k
    by_cases h : k = i
    · subst h; simp only [↓reduceDIte]; exact continuous_sigmaMk.comp φ.continuous
    · simp only [h, ↓reduceDIte]; exact continuous_sigmaMk
  continuous_invFun := by
    rw [continuous_sigma_iff]
    intro k
    by_cases h : k = i
    · subst h; simp only [↓reduceDIte]; exact continuous_sigmaMk.comp φ.symm.continuous
    · simp only [h, ↓reduceDIte]; exact continuous_sigmaMk

@[simp]
theorem sigmaFiberHomeo_apply_self {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] (i : ι) (φ : X i ≃ₜ X i) (x : X i) :
    sigmaFiberHomeo i φ ⟨i, x⟩ = ⟨i, φ x⟩ := by
  simp [sigmaFiberHomeo]

@[simp]
theorem sigmaFiberHomeo_apply_ne {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] {i k : ι} (h : k ≠ i) (φ : X i ≃ₜ X i) (x : X k) :
    sigmaFiberHomeo i φ ⟨k, x⟩ = ⟨k, x⟩ := by
  simp [sigmaFiberHomeo, h]

theorem sigmaFiberHomeo_one {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] (i : ι) :
    (sigmaFiberHomeo i (1 : X i ≃ₜ X i) : (Σ k : ι, X k) ≃ₜ (Σ k : ι, X k)) = 1 := by
  rw [Homeomorph.ext_iff]
  rintro ⟨k, x⟩
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem sigmaFiberHomeo_mul {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] (i : ι) (φ ψ : X i ≃ₜ X i) :
    sigmaFiberHomeo i (φ * ψ) = sigmaFiberHomeo i φ * sigmaFiberHomeo i ψ := by
  rw [Homeomorph.ext_iff]
  rintro ⟨k, x⟩
  by_cases h : k = i
  · subst h; simp [Homeomorph.mul_apply]
  · simp [h, Homeomorph.mul_apply]

private theorem prod_list_ofFn_sigmaFiberHomeo {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] (i : ι) {m : ℕ} (g : Fin m → (X i ≃ₜ X i)) :
    (List.ofFn fun j ↦ sigmaFiberHomeo i (g j)).reverse.prod =
      sigmaFiberHomeo i (List.ofFn g).reverse.prod := by
  induction m with
  | zero => simp [sigmaFiberHomeo_one]
  | succ m ih =>
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, ih, ← sigmaFiberHomeo_mul]

private def liftCastSuccSigmaHomeo {p : ℕ} {X : Fin (p + 1) → Type*}
    [∀ i, TopologicalSpace (X i)]
    (φ : (Σ i : Fin p, X i.castSucc) ≃ₜ (Σ i : Fin p, X i.castSucc)) :
    (Σ i : Fin (p + 1), X i) ≃ₜ (Σ i : Fin (p + 1), X i) where
  toFun q := Fin.lastCases (motive := fun j ↦ X j → Σ i, X i)
    (fun x ↦ Sigma.mk (Fin.last p) x)
    (fun i x ↦ let r := φ ⟨i, x⟩; Sigma.mk r.1.castSucc r.2) q.1 q.2
  invFun q := Fin.lastCases (motive := fun j ↦ X j → Σ i, X i)
    (fun x ↦ Sigma.mk (Fin.last p) x)
    (fun i x ↦ let r := φ.symm ⟨i, x⟩; Sigma.mk r.1.castSucc r.2) q.1 q.2
  left_inv := fun ⟨k, x⟩ ↦ by
    induction k using Fin.lastCases with
    | last => dsimp only; rw [Fin.lastCases_last]; dsimp only; rw [Fin.lastCases_last]
    | cast i =>
      dsimp only; rw [Fin.lastCases_castSucc]; dsimp only; rw [Fin.lastCases_castSucc]
      exact congrArg (fun r : Σ j : Fin p, X j.castSucc ↦ Sigma.mk r.1.castSucc r.2)
        (φ.symm_apply_apply ⟨i, x⟩)
  right_inv := fun ⟨k, x⟩ ↦ by
    induction k using Fin.lastCases with
    | last => dsimp only; rw [Fin.lastCases_last]; dsimp only; rw [Fin.lastCases_last]
    | cast i =>
      dsimp only; rw [Fin.lastCases_castSucc]; dsimp only; rw [Fin.lastCases_castSucc]
      exact congrArg (fun r : Σ j : Fin p, X j.castSucc ↦ Sigma.mk r.1.castSucc r.2)
        (φ.apply_symm_apply ⟨i, x⟩)
  continuous_toFun := by
    rw [continuous_sigma_iff]
    intro k
    induction k using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact continuous_sigmaMk
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      have hemb : Continuous fun r : Σ j : Fin p, X j.castSucc ↦
          (Sigma.mk r.1.castSucc r.2 : Σ j : Fin (p + 1), X j) := by
        rw [continuous_sigma_iff]; intro j; exact continuous_sigmaMk
      exact hemb.comp (φ.continuous.comp
        (continuous_sigmaMk (σ := fun j : Fin p ↦ X j.castSucc)))
  continuous_invFun := by
    rw [continuous_sigma_iff]
    intro k
    induction k using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact continuous_sigmaMk
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      have hemb : Continuous fun r : Σ j : Fin p, X j.castSucc ↦
          (Sigma.mk r.1.castSucc r.2 : Σ j : Fin (p + 1), X j) := by
        rw [continuous_sigma_iff]; intro j; exact continuous_sigmaMk
      exact hemb.comp (φ.symm.continuous.comp
        (continuous_sigmaMk (σ := fun j : Fin p ↦ X j.castSucc)))

private theorem liftCastSuccSigmaHomeo_one {p : ℕ} {X : Fin (p + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] :
    (liftCastSuccSigmaHomeo (1 : (Σ i : Fin p, X i.castSucc) ≃ₜ _) :
      (Σ i : Fin (p + 1), X i) ≃ₜ _) = 1 := by
  rw [Homeomorph.ext_iff]
  rintro ⟨k, x⟩
  induction k using Fin.lastCases with
  | last =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Fin.lastCases_last, Homeomorph.one_apply]
  | cast i =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Fin.lastCases_castSucc, Homeomorph.one_apply]

private theorem liftCastSuccSigmaHomeo_mul {p : ℕ} {X : Fin (p + 1) → Type*}
    [∀ i, TopologicalSpace (X i)]
    (φ ψ : (Σ i : Fin p, X i.castSucc) ≃ₜ (Σ i : Fin p, X i.castSucc)) :
    liftCastSuccSigmaHomeo (φ * ψ) = liftCastSuccSigmaHomeo φ * liftCastSuccSigmaHomeo ψ := by
  rw [Homeomorph.ext_iff]
  rintro ⟨k, x⟩
  induction k using Fin.lastCases with
  | last =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Homeomorph.mul_apply, Fin.lastCases_last]
  | cast i =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Homeomorph.mul_apply, Fin.lastCases_castSucc]

private theorem liftCastSuccSigmaHomeo_sigmaFiberHomeo {p : ℕ} {X : Fin (p + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] (i : Fin p) (φ : X i.castSucc ≃ₜ X i.castSucc) :
    liftCastSuccSigmaHomeo (sigmaFiberHomeo i φ) = sigmaFiberHomeo i.castSucc φ := by
  rw [Homeomorph.ext_iff]
  rintro ⟨k, x⟩
  induction k using Fin.lastCases with
  | last =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Fin.lastCases_last]
    rw [sigmaFiberHomeo_apply_ne (Fin.castSucc_ne_last i).symm]
  | cast j =>
    simp only [liftCastSuccSigmaHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Fin.lastCases_castSucc]
    by_cases hji : j = i
    · subst hji; rw [sigmaFiberHomeo_apply_self, sigmaFiberHomeo_apply_self]
    · have hne : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hji
      rw [sigmaFiberHomeo_apply_ne hji, sigmaFiberHomeo_apply_ne hne]

/-- Combined tuple on `Fin (∑ i : Fin p, n i)` acting on `Σ i : Fin p, X i` block-by-block via
`finSigmaFinEquiv` and `sigmaFiberHomeo` (Section 3.1, Example 3.18, line 603). -/
def disjointSumTuple {p : ℕ} (n : Fin p → ℕ) {X : Fin p → Type*}
    [∀ i, TopologicalSpace (X i)] (f : ∀ i : Fin p, Fin (n i) → (X i ≃ₜ X i))
    (k : Fin (∑ i : Fin p, n i)) :
    (Σ i : Fin p, X i) ≃ₜ (Σ i : Fin p, X i) :=
  let q := finSigmaFinEquiv.symm k
  sigmaFiberHomeo q.1 (f q.1 q.2)

private theorem list_ofFn_disjointSumTuple_reverse_prod {p : ℕ} (n : Fin p → ℕ)
    {X : Fin p → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i : Fin p, Fin (n i) → (X i ≃ₜ X i))
    (hf : ∀ i, (List.ofFn (f i)).reverse.prod = 1) :
    (List.ofFn (disjointSumTuple n f)).reverse.prod = 1 := by
  induction p with
  | zero =>
    have hlen : (List.ofFn (disjointSumTuple n f)).length = 0 := by simp
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp
  | succ p ih =>
    set S := ∑ i : Fin p, n i.castSucc
    set m := n (Fin.last p)
    have hsum : ∑ i : Fin (p + 1), n i = S + m := Fin.sum_univ_castSucc n
    let g : Fin (S + m) → (Σ i : Fin (p + 1), X i) ≃ₜ (Σ i : Fin (p + 1), X i) :=
      fun k ↦ disjointSumTuple n f (k.cast hsum.symm)
    have hlist_eq : List.ofFn (disjointSumTuple n f) = List.ofFn g :=
      List.ext_getElem (by simp only [List.length_ofFn, hsum]) (fun i hi1 _ ↦ by simp [g])
    rw [hlist_eq, List.ofFn_add, List.reverse_append, List.prod_append]
    have hfst : ∀ a : Fin S,
        g (Fin.castAdd m a) = liftCastSuccSigmaHomeo
          (disjointSumTuple (fun i : Fin p ↦ n i.castSucc) (fun i : Fin p ↦ f i.castSucc) a) := by
      intro a
      set q₀ := (finSigmaFinEquiv (n := fun i : Fin p ↦ n i.castSucc)).symm a
      have hcast : (Fin.castAdd m a).cast hsum.symm = finSigmaFinEquiv ⟨q₀.1.castSucc, q₀.2⟩ := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
        have ha_val : (finSigmaFinEquiv (n := fun i : Fin p ↦ n i.castSucc) q₀).val = a.val :=
          congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply a)
        rw [← ha_val, finSigmaFinEquiv_apply]
        congr 1
      dsimp only [g, disjointSumTuple]
      rw [hcast, Equiv.symm_apply_apply]
      exact (liftCastSuccSigmaHomeo_sigmaFiberHomeo q₀.1 (f q₀.1.castSucc q₀.2)).symm
    have hsnd : ∀ b : Fin m,
        g (Fin.natAdd S b) = sigmaFiberHomeo (Fin.last p) (f (Fin.last p) b) := by
      intro b
      have hcast : (Fin.natAdd S b).cast hsum.symm = finSigmaFinEquiv ⟨Fin.last p, b⟩ := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
        congr 1
      dsimp only [g, disjointSumTuple]
      rw [hcast, Equiv.symm_apply_apply]
    have hprod1 : (List.ofFn fun i : Fin S ↦ g (Fin.castLE (Nat.le_add_right S m) i)).reverse.prod =
        1 := by
      have hmap0 : (List.ofFn fun i : Fin S ↦ g (Fin.castLE (Nat.le_add_right S m) i)) =
          (List.ofFn (disjointSumTuple (fun i : Fin p ↦ n i.castSucc)
            (fun i : Fin p ↦ f i.castSucc))).map liftCastSuccSigmaHomeo :=
        List.ext_getElem (by simp only [List.length_ofFn, List.length_map]; dsimp only [S])
          (fun i hi1 _ ↦ by
            simp only [List.getElem_ofFn, List.getElem_map]
            exact hfst ⟨i, by simp only [List.length_ofFn] at hi1; exact hi1⟩)
      have hhom : ∀ L : List ((Σ i : Fin p, X i.castSucc) ≃ₜ _),
          (L.map liftCastSuccSigmaHomeo).prod = liftCastSuccSigmaHomeo L.prod := by
        intro L
        induction L with
        | nil => simp [liftCastSuccSigmaHomeo_one]
        | cons x xs ihl => simp [liftCastSuccSigmaHomeo_mul, ihl]
      rw [hmap0, ← List.map_reverse, hhom,
        ih (fun i ↦ n i.castSucc) (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc),
        liftCastSuccSigmaHomeo_one]
    have hprod2 : (List.ofFn fun b : Fin m ↦ g (Fin.natAdd S b)).reverse.prod = 1 := by
      have hmap : (List.ofFn fun b : Fin m ↦ g (Fin.natAdd S b)) =
          List.ofFn fun b : Fin m ↦ sigmaFiberHomeo (Fin.last p) (f (Fin.last p) b) :=
        List.ext_getElem (by simp) (fun i hi1 _ ↦ by simp [hsnd])
      rw [hmap, prod_list_ofFn_sigmaFiberHomeo, hf (Fin.last p), sigmaFiberHomeo_one]
    rw [hprod2, hprod1, one_mul]

/-- Positivity of `∑ i : Fin p, n i` when `p ≠ 0` and each `n i` is `NeZero`. -/
theorem neZero_sum_of_neZero {p : ℕ} (hp : p ≠ 0) (n : Fin p → ℕ)
    [∀ i, NeZero (n i)] : NeZero (∑ i : Fin p, n i) := by
  refine ⟨fun hsum ↦ ?_⟩
  have i₀ : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hle : n i₀ ≤ ∑ i : Fin p, n i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  exact NeZero.ne (n i₀) (Nat.eq_zero_of_le_zero (hsum ▸ hle))

/-- General disjoint cotranslation of `C_{n₁ + ... + n_p}` on `∐_{i=1}^p X_i` assembled from
tuples `f i : Fin (n i) → (X i ≃ₜ X i)` on each summand (Section 3.1, Example 3.18, line 603). -/
def disjointSumCyclicCotranslation {p : ℕ} (n : Fin p → ℕ) [∀ i, NeZero (n i)]
    {X : Fin p → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i : Fin p, Fin (n i) → (X i ≃ₜ X i)) :
    Multiplicative (ZMod (∑ i : Fin p, n i)) → Multiplicative (ZMod (∑ i : Fin p, n i)) →
      ((Σ i : Fin p, X i) ≃ₜ (Σ i : Fin p, X i)) :=
  if hp : p = 0 then fun _ _ ↦ 1
  else
    have : NeZero (∑ i : Fin p, n i) := neZero_sum_of_neZero hp n
    cyclicCotranslationOfTuple (disjointSumTuple n f)

theorem isCotranslation_disjointSumCyclicCotranslation {p : ℕ} (n : Fin p → ℕ)
    [∀ i, NeZero (n i)] {X : Fin p → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i : Fin p, Fin (n i) → (X i ≃ₜ X i))
    (hf : ∀ i : Fin p, (List.ofFn (f i)).reverse.prod = 1) :
    IsCotranslation (disjointSumCyclicCotranslation n f) := by
  dsimp only [disjointSumCyclicCotranslation]
  split_ifs with hp
  · intro _ _ _
    simp
  · have : NeZero (∑ i : Fin p, n i) := neZero_sum_of_neZero hp n
    exact isCotranslation_cyclicCotranslationOfTuple (disjointSumTuple n f)
      (list_ofFn_disjointSumTuple_reverse_prod n f hf)

/-! ### 2. Dihedral groups `D_{2n}` and Examples 3.19–3.20 (lines 612–702) -/

/-- The five relation-preservation conditions (lines 614–619) characterizing generator maps
`A_r, A_s : DihedralGroup n → M` defining a cotranslation of `D_{2n}`. -/
structure DihedralCotranslationConds (n : ℕ) [NeZero n] {M : Type*} [Group M]
    (A_r A_s : DihedralGroup n → M) : Prop where
  /-- Cycle condition along `r`-cosets. -/
  rot_cycle : ∀ i : ZMod n, prodForward (fun t : ℤ ↦ A_r (DihedralGroup.r (i + t))) 0 n = 1
  /-- Cycle condition along `sr`-cosets. -/
  refl_cycle : ∀ i : ZMod n, prodForward (fun t : ℤ ↦ A_r (DihedralGroup.sr (i - t))) 0 n = 1
  /-- Involution conditions `s² = e` along `r^i` and `sr^i`. -/
  refl_inv : ∀ i : ZMod n, A_s (DihedralGroup.sr i) * A_s (DihedralGroup.r i) = 1 ∧
      A_s (DihedralGroup.r i) * A_s (DihedralGroup.sr i) = 1
  /-- Compatibility of `(sr)² = e` starting at `r^i`. -/
  rel_sr_r : ∀ i : ZMod n, A_s (DihedralGroup.sr i) * A_r (DihedralGroup.sr (i + 1)) *
      A_s (DihedralGroup.r (i + 1)) * A_r (DihedralGroup.r i) = 1
  /-- Compatibility of `(sr)² = e` starting at `sr^i`. -/
  rel_r_sr : ∀ i : ZMod n, A_s (DihedralGroup.r i) * A_r (DihedralGroup.r (i - 1)) *
      A_s (DihedralGroup.sr (i - 1)) * A_r (DihedralGroup.sr i) = 1

/-- Step sequence `t ↦ A_r (r 1 ^ t * g)` along left-translates by the rotation generator. -/
def dihedralRotStep {n : ℕ} {M : Type*} (A_r : DihedralGroup n → M)
    (g : DihedralGroup n) (t : ℤ) : M :=
  A_r (DihedralGroup.r 1 ^ t * g)

private theorem prodForward_dihedralRotStep_shift {n : ℕ} {M : Type*} [Monoid M]
    (A_r : DihedralGroup n → M) (g : DihedralGroup n) (s : ℤ) (m : ℕ) :
    prodForward (dihedralRotStep A_r g) s m =
      prodForward (dihedralRotStep A_r (DihedralGroup.r 1 ^ s * g)) 0 m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prodForward_succ, prodForward_succ, ih]
    simp only [dihedralRotStep, zero_add, zpow_add, add_comm s, mul_assoc]

private theorem prodForward_dihedralRotStep_period {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s)
    (g : DihedralGroup n) : prodForward (dihedralRotStep A_r g) 0 n = 1 := by
  cases g with
  | r i => convert h.rot_cycle i using 2; ext t; simp [dihedralRotStep, add_comm]
  | sr i => convert h.refl_cycle i using 2; ext t; simp [dihedralRotStep]

private theorem prodForward_dihedralRotStep_mul_period {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s)
    (g : DihedralGroup n) (q : ℕ) : prodForward (dihedralRotStep A_r g) 0 (n * q) = 1 := by
  induction q generalizing g with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, prodForward_add, zero_add, prodForward_dihedralRotStep_shift,
      prodForward_dihedralRotStep_period h, mul_one]
    exact ih _

/-- Cotranslation of `DihedralGroup n` generated by `A_r, A_s : DihedralGroup n → M`. -/
def dihedralCotranslationOfConds {n : ℕ} {M : Type*} [Group M]
    (A_r A_s : DihedralGroup n → M) : DihedralGroup n → DihedralGroup n → M
  | g, DihedralGroup.r k => prodForward (dihedralRotStep A_r g) 0 k.val
  | g, DihedralGroup.sr k =>
      prodForward (dihedralRotStep A_r (DihedralGroup.sr 0 * g)) 0 (-k).val * A_s g

private theorem dihedral_rot_cocycle {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s)
    (g : DihedralGroup n) (j k : ZMod n) :
    dihedralCotranslationOfConds A_r A_s g (DihedralGroup.r (j + k)) =
      dihedralCotranslationOfConds A_r A_s (DihedralGroup.r k * g) (DihedralGroup.r j) *
        dihedralCotranslationOfConds A_r A_s g (DihedralGroup.r k) := by
  simp only [dihedralCotranslationOfConds]
  have hval : (j + k).val + n * ((j.val + k.val) / n) = j.val + k.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div (j.val + k.val) n
  have h1 : prodForward (dihedralRotStep A_r g) 0 ((j + k).val + n * ((j.val + k.val) / n)) =
      prodForward (dihedralRotStep A_r g) 0 ((j + k).val) := by
    rw [Nat.add_comm, prodForward_add, prodForward_dihedralRotStep_shift,
      prodForward_dihedralRotStep_mul_period h, one_mul]
  rw [← h1, hval, prodForward_add, prodForward_dihedralRotStep_shift]
  congr 3
  simp

private theorem dihedral_sr_step_comm {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s)
    (g : DihedralGroup n) :
    A_s (DihedralGroup.r 1 * g) * A_r g =
      dihedralCotranslationOfConds A_r A_s (DihedralGroup.sr 0 * g) (DihedralGroup.r (-1)) *
        A_s g := by
  have hval_neg1 : (-1 : ZMod n).val = n - 1 := by
    rcases n with _ | m; exacts [absurd rfl (NeZero.ne 0), ZMod.val_neg_one m]
  have hsplit : prodForward (dihedralRotStep A_r (DihedralGroup.sr 0 * g)) 0 ((n - 1) + 1) =
      dihedralRotStep A_r (DihedralGroup.sr 0 * g) (n - 1 : ℕ) *
      dihedralCotranslationOfConds A_r A_s (DihedralGroup.sr 0 * g) (DihedralGroup.r (-1)) := by
    rw [prodForward_succ]
    simp [dihedralCotranslationOfConds, hval_neg1]
  rw [Nat.sub_add_cancel NeZero.one_le, prodForward_dihedralRotStep_period h] at hsplit
  rw [eq_inv_of_mul_eq_one_right hsplit.symm]
  have hpow_neg1 : DihedralGroup.r (1 : ZMod n) ^ ((n - 1 : ℕ) : ℤ) = DihedralGroup.r (-1) := by
    rw [DihedralGroup.r_zpow, one_mul, Int.cast_natCast,
      Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  cases g with
  | r i =>
    have h4 : A_r (DihedralGroup.sr (i + 1)) * (A_s (DihedralGroup.r (i + 1)) *
        A_r (DihedralGroup.r i)) = (A_s (DihedralGroup.sr i))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h.rel_sr_r i)
    rw [inv_eq_of_mul_eq_one_right (h.refl_inv i).1] at h4
    simpa [dihedralRotStep, hpow_neg1, add_comm] using eq_inv_mul_of_mul_eq h4
  | sr i =>
    have h5 : A_r (DihedralGroup.r (i - 1)) * (A_s (DihedralGroup.sr (i - 1)) *
        A_r (DihedralGroup.sr i)) = (A_s (DihedralGroup.r i))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h.rel_r_sr i)
    rw [inv_eq_of_mul_eq_one_right (h.refl_inv i).2] at h5
    simpa [dihedralRotStep, hpow_neg1, neg_add_eq_sub 1 i] using eq_inv_mul_of_mul_eq h5

private theorem dihedral_sr_rot_comm {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s)
    (g : DihedralGroup n) (k : ZMod n) :
    A_s (DihedralGroup.r k * g) * dihedralCotranslationOfConds A_r A_s g (DihedralGroup.r k) =
      dihedralCotranslationOfConds A_r A_s (DihedralGroup.sr 0 * g) (DihedralGroup.r (-k)) *
        A_s g := by
  rw [(ZMod.natCast_zmod_val k).symm]
  generalize k.val = m
  induction m generalizing g with
  | zero => simp [dihedralCotranslationOfConds]
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : ZMod n) = (m : ZMod n) + 1 := Nat.cast_add_one m
    have hsplit_r : DihedralGroup.r ((m + 1 : ℕ) : ZMod n) =
        DihedralGroup.r (m : ZMod n) * DihedralGroup.r 1 := by rw [hcast, DihedralGroup.r_mul_r]
    have hstep1 : dihedralCotranslationOfConds A_r A_s g (DihedralGroup.r ((m + 1 : ℕ) : ZMod n)) =
        dihedralCotranslationOfConds A_r A_s (DihedralGroup.r 1 * g)
          (DihedralGroup.r (m : ZMod n)) * A_r g := by
      rw [hcast, dihedral_rot_cocycle h]
      congr 1
      by_cases hn : n = 1
      · subst hn
        simp only [dihedralCotranslationOfConds, show (1 : ZMod 1) = 0 from
          Subsingleton.elim 1 0, ZMod.val_zero, prodForward_zero]
        cases g with
        | r i => rw [Subsingleton.elim i 0]; simpa using (h.rot_cycle 0).symm
        | sr i => rw [Subsingleton.elim i 0]; simpa using (h.refl_cycle 0).symm
      · have _ : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn)⟩
        simp [dihedralCotranslationOfConds, ZMod.val_one n, dihedralRotStep]
    rw [hsplit_r, mul_assoc, ← hsplit_r, hstep1, ← mul_assoc, ih (DihedralGroup.r 1 * g),
      mul_assoc, dihedral_sr_step_comm h g, ← mul_assoc]
    congr 1
    rw [show DihedralGroup.sr 0 * (DihedralGroup.r 1 * g) =
        DihedralGroup.r (-1) * (DihedralGroup.sr 0 * g) by
          cases g <;> simp [sub_eq_add_neg, add_comm],
      ← dihedral_rot_cocycle h]
    congr 2
    push_cast
    abel_nf

theorem isCotranslation_dihedralCotranslationOfConds {n : ℕ} [NeZero n] {M : Type*} [Group M]
    {A_r A_s : DihedralGroup n → M} (h : DihedralCotranslationConds n A_r A_s) :
    IsCotranslation (dihedralCotranslationOfConds A_r A_s) := by
  intro g x y
  cases x with
  | r k => cases y with
    | r j => rw [DihedralGroup.r_mul_r]; exact dihedral_rot_cocycle h g j k
    | sr j =>
      rw [DihedralGroup.sr_mul_r]
      have hsr := dihedral_sr_rot_comm h g k
      change dihedralCotranslationOfConds A_r A_s g (DihedralGroup.sr (j + k)) = _
      simp only [dihedralCotranslationOfConds] at hsr ⊢
      rw [mul_assoc, hsr, ← mul_assoc, show DihedralGroup.sr 0 * (DihedralGroup.r k * g) =
        DihedralGroup.r (-k) * (DihedralGroup.sr 0 * g) by
          cases g <;> simp [sub_eq_add_neg, add_comm]]
      have hrot := dihedral_rot_cocycle h (DihedralGroup.sr 0 * g) (-j) (-k)
      simp only [dihedralCotranslationOfConds] at hrot
      rw [← hrot]
      congr 2
      abel_nf
  | sr k => cases y with
    | r j =>
      rw [DihedralGroup.r_mul_sr]
      simp only [dihedralCotranslationOfConds]
      rw [← mul_assoc]
      congr 1
      have hrot := dihedral_rot_cocycle h (DihedralGroup.sr 0 * g) j (-k)
      simp only [dihedralCotranslationOfConds] at hrot
      rw [show DihedralGroup.sr k * g = DihedralGroup.r (-k) * (DihedralGroup.sr 0 * g) by
        cases g <;> simp [sub_eq_add_neg, add_comm], ← hrot]
      congr 2
      abel
    | sr j =>
      have hsr_eq := (dihedral_sr_rot_comm h g k).symm
      have h3 : A_s (DihedralGroup.sr k * g) * A_s (DihedralGroup.r k * g) = 1 := by
        cases g with
        | r i => simpa [sub_eq_add_neg, add_comm] using (h.refl_inv (i + k)).1
        | sr i => simpa [sub_eq_add_neg, add_comm] using (h.refl_inv (i - k)).2
      rw [DihedralGroup.sr_mul_sr]
      simp only [dihedralCotranslationOfConds] at hsr_eq ⊢
      rw [hsr_eq, ← mul_assoc, show DihedralGroup.sr 0 * (DihedralGroup.sr k * g) =
          DihedralGroup.r k * g by cases g <;> simp,
        mul_assoc _ (A_s (DihedralGroup.sr k * g)), h3, mul_one]
      have hrot := dihedral_rot_cocycle h g (-j) k
      simp only [dihedralCotranslationOfConds] at hrot
      rw [← hrot]
      congr 2
      abel

/-! #### Examples 3.19 and 3.20 (Dihedral cotranslations on `X × ℤ` and `(ℝ × ℝ) × ℤ`) -/

/-- Fiber shift homeomorphism `(x, k) ↦ (x, k - 1)` on `X × ℤ`. -/
def integerFiberShift {X : Type*} [TopologicalSpace X] : (X × ℤ) ≃ₜ (X × ℤ) where
  toFun p := (p.1, p.2 - 1)
  invFun p := (p.1, p.2 + 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem integerFiberShift_apply {X : Type*} [TopologicalSpace X] (p : X × ℤ) :
    (integerFiberShift : (X × ℤ) ≃ₜ (X × ℤ)) p = (p.1, p.2 - 1) := rfl

@[simp]
theorem integerFiberShift_symm_apply {X : Type*} [TopologicalSpace X] (p : X × ℤ) :
    (integerFiberShift : (X × ℤ) ≃ₜ (X × ℤ)).symm p = (p.1, p.2 + 1) := rfl

/-- Lift of `φ : X ≃ₜ X` acting on even `ℤ`-fibers of `X × ℤ` (`A_e`). -/
def evenFiberHomeo {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) : (X × ℤ) ≃ₜ (X × ℤ) :=
  fiberHomeo (fun k : ℤ ↦ Even k) φ

@[simp]
theorem evenFiberHomeo_apply {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) (p : X × ℤ) :
    evenFiberHomeo φ p = if Even p.2 then (φ p.1, p.2) else p := rfl

/-- Lift of `φ : X ≃ₜ X` acting on odd `ℤ`-fibers of `X × ℤ` (`A_o`). -/
def oddFiberHomeo {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) : (X × ℤ) ≃ₜ (X × ℤ) :=
  fiberHomeo (fun k : ℤ ↦ ¬ Even k) φ

@[simp]
theorem oddFiberHomeo_apply {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) (p : X × ℤ) :
    oddFiberHomeo φ p = if ¬ Even p.2 then (φ p.1, p.2) else p := rfl

@[simp]
theorem oddFiberHomeo_symm_apply {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) (p : X × ℤ) :
    (oddFiberHomeo φ).symm p = if ¬ Even p.2 then (φ.symm p.1, p.2) else p := rfl

private theorem oddFiberHomeo_mul {X : Type*} [TopologicalSpace X] (φ ψ : X ≃ₜ X) :
    oddFiberHomeo (φ * ψ) = oddFiberHomeo φ * oddFiberHomeo ψ := fiberHomeo_mul _ φ ψ

private theorem integerFiberShift_conj_oddFiberHomeo {X : Type*} [TopologicalSpace X]
    (φ : X ≃ₜ X) :
    integerFiberShift⁻¹ * oddFiberHomeo φ * integerFiberShift = evenFiberHomeo φ := by
  rw [Homeomorph.ext_iff]
  rintro ⟨x, k⟩
  dsimp only [Homeomorph.mul_apply, Homeomorph.inv_apply, integerFiberShift, oddFiberHomeo,
    evenFiberHomeo, fiberHomeo_apply]
  have hev : Even (k - 1) ↔ ¬ Even k := Int.even_sub_one
  by_cases hk : Even k <;> simp [hk, hev]

private theorem integerFiberShift_conj_evenFiberHomeo {X : Type*} [TopologicalSpace X]
    (φ : X ≃ₜ X) :
    integerFiberShift * evenFiberHomeo φ * integerFiberShift⁻¹ = oddFiberHomeo φ := by
  rw [← integerFiberShift_conj_oddFiberHomeo]
  group

/-- Repaired rotational generator map `B_r` for Example 3.20 with cyclic shift
`B_r (sr i) = (A_o (a^{i - 1}))⁻¹`. -/
def ex319MapBr {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : Multiplicative (ZMod n) → (X ≃ₜ X)) : DihedralGroup n → ((X × ℤ) ≃ₜ (X × ℤ))
  | DihedralGroup.r i => evenFiberHomeo (A (Multiplicative.ofAdd i))
  | DihedralGroup.sr i => (oddFiberHomeo (A (Multiplicative.ofAdd (i - 1))))⁻¹

/-- Reflection generator map `B_s` for Example 3.20 mapping `r^i` to `integerFiberShift` and
`sr^i` to `integerFiberShift⁻¹`. -/
def ex319MapBs {n : ℕ} {X : Type*} [TopologicalSpace X] :
    DihedralGroup n → ((X × ℤ) ≃ₜ (X × ℤ))
  | DihedralGroup.r _ => integerFiberShift
  | DihedralGroup.sr _ => integerFiberShift⁻¹

@[simp]
theorem ex319MapBs_r {n : ℕ} {X : Type*} [TopologicalSpace X] (i : ZMod n) :
    (ex319MapBs (.r i) : (X × ℤ) ≃ₜ (X × ℤ)) = integerFiberShift := rfl

@[simp]
theorem ex319MapBs_sr {n : ℕ} {X : Type*} [TopologicalSpace X] (i : ZMod n) :
    (ex319MapBs (.sr i) : (X × ℤ) ≃ₜ (X × ℤ)) = integerFiberShift⁻¹ := rfl

theorem ex319_dihedralConds {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    {A : Multiplicative (ZMod n) → (X ≃ₜ X)}
    (hA : ∀ i : ZMod n, prodForward (fun t : ℤ ↦ A (Multiplicative.ofAdd (i + t))) 0 n = 1) :
    DihedralCotranslationConds n (ex319MapBr A) ex319MapBs where
  rot_cycle i := by
    change prodForward (fun t ↦ fiberHomeo (fun k : ℤ ↦ Even k)
      (A (Multiplicative.ofAdd (i + t)))) 0 n = 1
    rw [prodForward_fiberHomeo, hA i, fiberHomeo_one]
  refl_cycle i := by
    have hinv_prod (m : ℕ) : prodForward (fun t : ℤ ↦ ex319MapBr A (DihedralGroup.sr (i - t))) 0 m =
        (oddFiberHomeo (prodForward (fun t : ℤ ↦
          A (Multiplicative.ofAdd ((i - (m : ℤ)) + t))) 0 m))⁻¹ := by
      induction m with
      | zero => simp [oddFiberHomeo, fiberHomeo_one]
      | succ m ih =>
        rw [prodForward_succ, ih, prodForward_succ_left, prodForward_shift]
        have harg : (fun t : ℤ ↦
              A (Multiplicative.ofAdd (i - ((m + 1 : ℕ) : ℤ) + ((t + 1 : ℤ) : ZMod n)))) =
            (fun t : ℤ ↦ A (Multiplicative.ofAdd ((i - (m : ℤ)) + t))) := by
          ext t
          congr 1
          apply congrArg Multiplicative.ofAdd
          push_cast
          abel_nf
        have hlead : ex319MapBr A (DihedralGroup.sr (i - ((0 + (m : ℤ) : ℤ) : ZMod n))) =
            (oddFiberHomeo (A (Multiplicative.ofAdd (i - ((m + 1 : ℕ) : ℤ) + (0 : ℤ)))))⁻¹ := by
          dsimp only [ex319MapBr]
          congr 4
          push_cast
          abel_nf
        rw [hlead, harg, ← mul_inv_rev, oddFiberHomeo_mul]
    rw [hinv_prod n, hA (i - (n : ℤ)), oddFiberHomeo, fiberHomeo_one, inv_one]
  refl_inv _ := by simp
  rel_sr_r i := by
    simp only [ex319MapBs_sr, ex319MapBs_r, ex319MapBr, add_sub_cancel_right]
    rw [← integerFiberShift_conj_oddFiberHomeo]
    group
  rel_r_sr i := by
    simp only [ex319MapBs_r, ex319MapBs_sr, ex319MapBr]
    rw [integerFiberShift_conj_evenFiberHomeo, mul_inv_cancel]

/-- Invertible linear homeomorphism of `ℝ × ℝ` given explicit forward and inverse matrix entries.
-/
noncomputable def linear2DHomeo (a b c d a' b' c' d' : ℝ)
    (hl1 : a * a' + c * b' = 1) (hl2 : b * a' + d * b' = 0)
    (hl3 : a * c' + c * d' = 0) (hl4 : b * c' + d * d' = 1)
    (hr1 : a' * a + c' * b = 1) (hr2 : b' * a + d' * b = 0)
    (hr3 : a' * c + c' * d = 0) (hr4 : b' * c + d' * d = 1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 * a + p.2 * b, p.1 * c + p.2 * d)
  invFun p := (p.1 * a' + p.2 * b', p.1 * c' + p.2 * d')
  left_inv p := by
    ext <;> dsimp only <;> [linear_combination p.1 * hl1 + p.2 * hl2;
      linear_combination p.1 * hl3 + p.2 * hl4]
  right_inv p := by
    ext <;> dsimp only <;> [linear_combination p.1 * hr1 + p.2 * hr2;
      linear_combination p.1 * hr3 + p.2 * hr4]
  continuous_toFun := (by fun_prop)
  continuous_invFun := (by fun_prop)

/-- Counterclockwise rotation homeomorphism of `ℝ × ℝ` by angle `ζ`. -/
noncomputable def rot2DHomeo (ζ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  linear2DHomeo (Real.cos ζ) (-Real.sin ζ) (Real.sin ζ) (Real.cos ζ)
    (Real.cos (-ζ)) (-Real.sin (-ζ)) (Real.sin (-ζ)) (Real.cos (-ζ))
    (by simp [← sq, Real.cos_sq_add_sin_sq]) (by simp [mul_comm]) (by simp [mul_comm])
    (by simp [← sq, add_comm, Real.cos_sq_add_sin_sq]) (by simp [← sq, Real.cos_sq_add_sin_sq])
    (by simp [mul_comm]) (by simp [mul_comm]) (by simp [← sq, add_comm, Real.cos_sq_add_sin_sq])

theorem rot2DHomeo_add (ζ₁ ζ₂ : ℝ) : rot2DHomeo (ζ₁ + ζ₂) = rot2DHomeo ζ₁ * rot2DHomeo ζ₂ := by
  rw [Homeomorph.ext_iff]
  rintro ⟨x, y⟩
  change (rot2DHomeo (ζ₁ + ζ₂)) (x, y) = (rot2DHomeo ζ₁) ((rot2DHomeo ζ₂) (x, y))
  ext <;> simp only [rot2DHomeo, linear2DHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    Real.cos_add, Real.sin_add] <;> ring

theorem rot2DHomeo_two_pi_mul_int (m : ℤ) : rot2DHomeo (2 * Real.pi * m) = 1 := by
  have hcos : Real.cos (2 * Real.pi * m) = 1 := by
    rw [mul_comm (2 * Real.pi), Real.cos_int_mul_two_pi]
  have hsin : Real.sin (2 * Real.pi * m) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  rw [Homeomorph.ext_iff]
  rintro ⟨x, y⟩
  change (rot2DHomeo (2 * Real.pi * m)) (x, y) = (x, y)
  ext <;> simp [rot2DHomeo, linear2DHomeo, hcos, hsin]

/-- Rotation tuple `(rot2DHomeo α, rot2DHomeo β, rot2DHomeo γ)` used in Example 3.19. -/
noncomputable def ex318Tuple (α β γ : ℝ) : Fin 3 → ((ℝ × ℝ) ≃ₜ (ℝ × ℝ))
  | ⟨0, _⟩ => rot2DHomeo α
  | ⟨1, _⟩ => rot2DHomeo β
  | ⟨2, _⟩ => rot2DHomeo γ

/-- Repaired `D_6` cotranslation on `(ℝ × ℝ) × ℤ` from Example 3.19 for `α + β + γ ∈ 2πℤ`. -/
noncomputable def ex318Cotranslation (α β γ : ℝ) :
    DihedralGroup 3 → DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ)) :=
  let A : Multiplicative (ZMod 3) → ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)) := fun g ↦
    ex318Tuple α β γ ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
  dihedralCotranslationOfConds (ex319MapBr A) ex319MapBs

private theorem rot2DHomeo_cycle3 {x y z : ℝ} {m : ℤ} (h : x + y + z = 2 * Real.pi * m) :
    rot2DHomeo z * (rot2DHomeo y * rot2DHomeo x) = 1 := by
  rw [← rot2DHomeo_add, ← rot2DHomeo_add, show z + (y + x) = 2 * Real.pi * m by linarith,
    rot2DHomeo_two_pi_mul_int]

theorem isCotranslation_ex318 {α β γ : ℝ} {m : ℤ} (hsum : α + β + γ = 2 * Real.pi * m) :
    IsCotranslation (ex318Cotranslation α β γ) := by
  apply isCotranslation_dihedralCotranslationOfConds
  apply ex319_dihedralConds
  intro i
  fin_cases i <;>
  · dsimp only
    simp only [toAdd_ofAdd, prodForward_succ, prodForward_zero, mul_one]
    exact rot2DHomeo_cycle3 (m := m) (by linarith)

/-- Explicit `C_3` homomorphism `ofAdd k ↦ rot2DHomeo (k.val * α)` when `3 * α = 2 * π * m`. -/
noncomputable def ex318RotMonoidHom (α : ℝ) {m : ℤ} (h3 : 3 * α = 2 * Real.pi * m) :
    Multiplicative (ZMod 3) →* ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)) where
  toFun g := rot2DHomeo ((Multiplicative.toAdd g).val * α)
  map_one' := by
    simpa using rot2DHomeo_two_pi_mul_int 0
  map_mul' g h := by
    simp only [toAdd_mul, ZMod.val_add]
    set s := (Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val
    have hdiv : ((s % 3 : ℕ) : ℝ) + 3 * ((s / 3 : ℕ) : ℝ) = (s : ℝ) := by
      exact_mod_cast Nat.mod_add_div s 3
    have hq : rot2DHomeo (((s / 3 : ℕ) : ℝ) * (3 * α)) = 1 := by
      have harg : (((s / 3 : ℕ) : ℝ) * (3 * α)) =
          2 * Real.pi * ((((s / 3 : ℕ) : ℤ) * m : ℤ) : ℝ) := by
        rw [h3, Int.cast_mul, Int.cast_natCast]
        ring
      rw [harg, rot2DHomeo_two_pi_mul_int]
    calc
      rot2DHomeo (((s % 3 : ℕ) : ℝ) * α)
        = rot2DHomeo (((s % 3 : ℕ) : ℝ) * α) * rot2DHomeo (((s / 3 : ℕ) : ℝ) * (3 * α)) := by
          rw [hq, mul_one]
      _ = rot2DHomeo ((s : ℝ) * α) := by
          rw [← rot2DHomeo_add]
          congr 1
          linear_combination α * hdiv
      _ = rot2DHomeo ((Multiplicative.toAdd g).val * α) *
          rot2DHomeo ((Multiplicative.toAdd h).val * α) := by
          rw [← rot2DHomeo_add]
          congr 1
          dsimp only [s]
          push_cast
          ring

/-- When `α = β` and `β = γ` with `α + β + γ = 2 * Real.pi * m`, the underlying `C_3`
rotational cotranslation `cyclicCotranslationOfTuple (ex318Tuple α β γ)` agrees with the classical
action `cotranslationOfMonoidHom (ex318RotMonoidHom α _)`. -/
theorem cyclicCotranslation_ex318Tuple_eq_monoidHom_of_eq {α β γ : ℝ} {m : ℤ}
    (hαβ : α = β) (hβγ : β = γ) (hsum : α + β + γ = 2 * Real.pi * m) :
    cyclicCotranslationOfTuple (ex318Tuple α β γ) =
      cotranslationOfMonoidHom (ex318RotMonoidHom α (m := m) (by linarith)) := by
  have hall : ∀ i : Fin 3, ex318Tuple α β γ i = rot2DHomeo α := by
    intro i
    fin_cases i <;> simp [ex318Tuple, hαβ, hβγ]
  funext g h
  change prodForward (cyclicSeq (ex318Tuple α β γ)) ((Multiplicative.toAdd g).val : ℤ)
    (Multiplicative.toAdd h).val = rot2DHomeo ((Multiplicative.toAdd h).val * α)
  generalize (Multiplicative.toAdd h).val = k
  induction k with
  | zero =>
    simpa using (rot2DHomeo_two_pi_mul_int 0).symm
  | succ k ih =>
    rw [prodForward_succ, ih, cyclicSeq, hall, ← rot2DHomeo_add]
    congr 1
    push_cast
    ring

/-- On `D_6` (`DihedralGroup 3`) acting on `(ℝ × ℝ) × ℤ`, `ex318Cotranslation α β γ` is never
induced by a group homomorphism `γ_hom : DihedralGroup 3 →* (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))`
(even when `α = β = γ`), because `ex318Cotranslation α β γ (.r 0) (.sr 0) = integerFiberShift`
whereas `ex318Cotranslation α β γ (.sr 0) (.sr 0) = integerFiberShift⁻¹` and
`integerFiberShift ≠ integerFiberShift⁻¹` (Section 3.1, Example 3.19, line 678). -/
theorem not_exists_monoidHom_ex318Cotranslation (α β γ : ℝ) :
    ¬ ∃ γ_hom : DihedralGroup 3 →* (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ)),
      ex318Cotranslation α β γ = cotranslationOfMonoidHom γ_hom := by
  rintro ⟨γ_hom, hγ⟩
  have h1 : ex318Cotranslation α β γ (DihedralGroup.r 0) (DihedralGroup.sr 0) =
      γ_hom (DihedralGroup.sr 0) := by
    rw [hγ]
    rfl
  have h2 : ex318Cotranslation α β γ (DihedralGroup.sr 0) (DihedralGroup.sr 0) =
      γ_hom (DihedralGroup.sr 0) := by
    rw [hγ]
    rfl
  have hshift1 : ex318Cotranslation α β γ (DihedralGroup.r 0) (DihedralGroup.sr 0) =
      integerFiberShift := by
    simp only [ex318Cotranslation, dihedralCotranslationOfConds, neg_zero, ZMod.val_zero,
      prodForward_zero, one_mul, ex319MapBs_r]
  have hshift2 : ex318Cotranslation α β γ (DihedralGroup.sr 0) (DihedralGroup.sr 0) =
      integerFiberShift⁻¹ := by
    simp only [ex318Cotranslation, dihedralCotranslationOfConds, neg_zero, ZMod.val_zero,
      prodForward_zero, one_mul, ex319MapBs_sr]
  have heq : (integerFiberShift : ((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ)) = integerFiberShift⁻¹ :=
    hshift1.symm.trans (h1.trans (h2.symm.trans hshift2))
  have hpt := DFunLike.congr_fun heq ((0, 0), (0 : ℤ))
  simp at hpt

/-- The "only if" implication of Example 3.19 (`main.tex` line 678): if `ex318Cotranslation α β γ`
corresponded to a group homomorphism `γ_hom`, then `α = β` and `β = γ`. -/
theorem ex318Cotranslation_only_if_eq {α β γ : ℝ}
    (h : ∃ γ_hom : DihedralGroup 3 →* (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ)),
      ex318Cotranslation α β γ = cotranslationOfMonoidHom γ_hom) :
    α = β ∧ β = γ :=
  absurd h (not_exists_monoidHom_ex318Cotranslation α β γ)

end Papers.arxiv_2406_16887
