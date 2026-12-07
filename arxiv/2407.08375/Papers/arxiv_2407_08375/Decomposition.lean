module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Dias, Bruno Dinis,
   "Flasque Meadows", arXiv:2407.08375 (v1), https://arxiv.org/abs/2407.08375.
   Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08375.MonoidProduct

/-!
# Common Meadow Decomposition Theorem

Formalization of the common meadow decomposition `M' = M_0 × (0 · M \ {abf}) ⊔ {abf}` and its
canonical homomorphism `Φ : M' → M` from Section 3 of João Dias and Bruno Dinis, *Flasque Meadows*
(`arXiv:2407.08375v1`, lines 517–587):
1. **Common-meadow structure on `M'` (`Theorem 3.8`, part 1)**:
   for every common meadow `M`, `PreMeadow.DecompositionMeadow M := MonoidProductMeadow (Fiber M ⊤)
   (ZeroMul M)` is a flasque common meadow.
2. **Surjectivity and quotient isomorphism (`line 586`)**: the canonical homomorphism
   `PreMeadow.decompositionHom M : PreMeadowHom (DecompositionMeadow M) M` sending `(x, e) ↦ x + e`
   and `abf ↦ abf` is surjective if and only if `M` is flasque, and when `M` is flasque the
   quotient `DecompositionMeadow M ⧸ (decompositionHom M).rker` is pre-meadow isomorphic to `M`.
3. **Field-fiber isomorphism (`Theorem 3.8`, part 2)**: whenever `M` is a
   flasque common meadow whose top fiber `Fiber M ⊤` is a field, `decompositionHom M` is a common
   meadow isomorphism `DecompositionMeadow M ≃ₘ M`.

## Main declarations
- `PreMeadow.DecompositionMeadow`, `PreMeadow.instCommonMeadowDecompositionMeadow`,
  `PreMeadow.isFlasque_decompositionMeadow`
- `PreMeadow.decompositionHom`, `PreMeadow.decompositionHom_surjective_iff`,
  `PreMeadow.quotientRkerDecompositionHomEquiv`
- `PreMeadow.decompositionEquivOfIsFieldFiberTop`,
  `PreMeadow.decompositionEquivOfIsFieldFiberTop_map_inv`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3, lines 517–587):
- Lines 517–548 (`Theorem 3.8`): `PreMeadow.DecompositionMeadow`,
  `PreMeadow.decompositionHom`, `PreMeadow.decompositionEquivOfIsFieldFiberTop`,
  `PreMeadow.decompositionEquivOfIsFieldFiberTop_map_inv`.
- Line 586 (surjectivity of `Φ` iff flasque and `M' / ker^R(Φ) ≅ M`):
  `PreMeadow.decompositionHom_surjective_iff`, `PreMeadow.quotientRkerDecompositionHomEquiv`.
-/

public section

universe u

namespace Papers.arxiv_2407_08375

open _root_.PreMeadow _root_.PreMeadowWithA _root_.CommonMeadow _root_.DirectedRingLattice
  _root_.RingIdealMeadow _root_.SubPreMeadow

namespace PreMeadow

section Decomposition
variable (M : Type u) [CommonMeadow M]

private theorem zero_ne_one_of_commonMeadow [Nontrivial M] : (0 : M) ≠ 1 := by
  intro h01
  have habf : (abf : M) = 0 := by rw [← inv_zero_eq_abf, h01, CommonMeadow.inv_one, ← h01]
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  have h := (add_abf a).trans (add_abf b).symm
  rw [habf, add_zero, add_zero] at h
  exact hab h

private theorem nontrivial_fiberTop [Nontrivial M] : Nontrivial (Fiber M ⊤) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one_of_commonMeadow M (by
    have h' := congrArg Fiber.val h
    rwa [Fiber.val_zero, Fiber.val_one, ZeroMul.val_top, add_zero] at h')⟩⟩

private theorem nontrivial_zeroMul [Nontrivial M] : Nontrivial (ZeroMul M) :=
  ⟨⟨⊤, ⊥, fun h ↦ zero_ne_one_of_commonMeadow M (by
    have h0 : (0 : M) = abf := congrArg ZeroMul.val h
    calc (0 : M) = abf := h0
      _ = 1 + abf := (add_abf 1).symm
      _ = 1 + 0 := by rw [h0]
      _ = 1 := add_zero 1)⟩⟩

private theorem subsingleton_zeroMul [Subsingleton M] : Subsingleton (ZeroMul M) :=
  ⟨fun _ _ ↦ ZeroMul.ext (Subsingleton.elim _ _)⟩

/-- The decomposition meadow `M' := M_0 × (0 · M \ {abf}) ⊔ {abf}` attached to a common meadow `M`
(`Theorem 3.8`). -/
abbrev DecompositionMeadow : Type u :=
  MonoidProductMeadow (Fiber M ⊤) (ZeroMul M)

/-- `DecompositionMeadow M` carries a canonical `CommonMeadow` instance (and hence `PreMeadow` and
`PreMeadowWithA` instances) for every common meadow `M` (`Theorem 3.8`).
-/
noncomputable instance instCommonMeadowDecompositionMeadow :
    CommonMeadow (DecompositionMeadow M) where
  add_assoc := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.add_assoc
  zero_add := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.zero_add
  add_zero := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.add_zero
  nsmul := nsmulRec
  add_comm := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.add_comm
  mul_assoc := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.mul_assoc
  one_mul := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.one_mul
  mul_one := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.mul_one
  npow := npowRec
  mul_comm := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.mul_comm
  left_distrib := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.left_distrib
  right_distrib := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.right_distrib
  neg_neg := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.neg_neg
  sub_eq_add_neg _ _ := rfl
  add_neg_eq_zero_mul := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.add_neg_eq_zero_mul
  zero_mul_add := by
    have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
    exact MonoidProductMeadow.instPreMeadow.zero_mul_add
  abf := none
  zero_mul_abf := MonoidProductMeadow.mul_none 0
  eq_abf_of_zero_mul_eq_abf {x} hx := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instPreMeadowWithA
        (R := Fiber M ⊤) (S := ZeroMul M)).eq_abf_of_zero_mul_eq_abf hx
  eq_abf_of_fiber_subsingleton {z} hz hsub := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instPreMeadowWithA
        (R := Fiber M ⊤) (S := ZeroMul M)).eq_abf_of_fiber_subsingleton hz hsub
  add_abf x := MonoidProductMeadow.add_none x
  inv := Inv.inv
  mul_inv_eq x := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instCommonMeadow (R := Fiber M ⊤) (S := ZeroMul M)).mul_inv_eq x
  mul_inv x y := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instCommonMeadow (R := Fiber M ⊤) (S := ZeroMul M)).mul_inv x y
  inv_one_add_zero_mul x := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instCommonMeadow
        (R := Fiber M ⊤) (S := ZeroMul M)).inv_one_add_zero_mul x
  inv_zero_eq_abf := by
    rcases subsingleton_or_nontrivial M with _ | _
    · have _ := subsingleton_zeroMul M
      exact Subsingleton.elim _ _
    · have _ : IsIdempotentCommMonoidWithZero (ZeroMul M) := ⟨ZeroMul.mul_self⟩
      have _ := nontrivial_fiberTop M
      exact (MonoidProductMeadow.instCommonMeadow
        (R := Fiber M ⊤) (S := ZeroMul M)).inv_zero_eq_abf

/-- `DecompositionMeadow M` is always flasque. -/
theorem isFlasque_decompositionMeadow : IsFlasque (DecompositionMeadow M) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · have _ := subsingleton_zeroMul M
    intro e₁ e₂ _ y
    exact ⟨⟨e₂.val, e₂.zero_mul_val⟩, Fiber.ext (Subsingleton.elim _ _)⟩
  · have _ := nontrivial_fiberTop M
    have _ := nontrivial_zeroMul M
    rw [isFlasque_iff_surjective_from_top]
    intro e ⟨z, hz⟩
    cases z with
    | none =>
      refine ⟨0, Fiber.ext ?_⟩
      change (0 : Fiber (DecompositionMeadow M) ⊤).val + e.val = none
      rw [← hz, MonoidProductMeadow.mul_none, MonoidProductMeadow.add_none]
    | some p =>
      have heval : e.val = some (0, p.2) := by
        rw [← hz, MonoidProductMeadow.zero_mul_some]
      refine ⟨⟨some (p.1, ⟨1, one_ne_zero⟩),
        by rw [MonoidProductMeadow.zero_mul_some, ZeroMul.val_top,
          MonoidProductMeadow.zero_def]⟩, Fiber.ext ?_⟩
      change some (p.1, ⟨1, one_ne_zero⟩) + e.val = some p
      rw [heval, MonoidProductMeadow.some_add_some_of_ne_zero (p := (p.1, ⟨1, one_ne_zero⟩))
        (q := (0, p.2)) (by simpa using p.2.2)]
      exact congrArg some (Prod.ext (_root_.add_zero p.1) (Subtype.ext (one_mul p.2.1)))

/-- Canonical pre-meadow homomorphism `Φ : DecompositionMeadow M → M` sending `(x, e) ↦ x + e` and
`abf ↦ abf` (`Theorem 3.8` proof and `line 586`). -/
@[expose] def decompositionHom : PreMeadowHom (DecompositionMeadow M) M where
  toFun z := match z with
    | none => abf
    | some p => p.1.val + p.2.1.val
  map_zero' := by
    rcases subsingleton_or_nontrivial M with _ | _
    · exact Subsingleton.elim _ _
    · have _ := nontrivial_zeroMul M
      rw [MonoidProductMeadow.zero_def]
      change (0 : Fiber M ⊤).val + (1 : ZeroMul M).val = 0
      rw [Fiber.val_zero, ZeroMul.val_top, ZeroMul.val_one, add_zero]
  map_one' := by
    rcases subsingleton_or_nontrivial M with _ | _
    · exact Subsingleton.elim _ _
    · have _ := nontrivial_zeroMul M
      rw [MonoidProductMeadow.one_def]
      change (1 : Fiber M ⊤).val + (1 : ZeroMul M).val = 1
      rw [Fiber.val_one, ZeroMul.val_top, ZeroMul.val_one, add_zero, add_zero]
  map_add' u v := by
    classical
    cases u with
    | none =>
      change abf = abf + _
      rw [abf_add]
    | some p => cases v with
      | none =>
        change abf = _ + abf
        rw [add_abf]
      | some q =>
        change (match (some p : DecompositionMeadow M) + some q with
            | none => abf
            | some r => r.1.val + r.2.1.val) =
          (p.1.val + p.2.1.val) + (q.1.val + q.2.1.val)
        by_cases hpq : p.2.1 * q.2.1 = 0
        · rw [MonoidProductMeadow.some_add_some_of_eq_zero hpq]
          have heq : p.2.1.val * q.2.1.val = abf := congrArg ZeroMul.val hpq
          calc abf = (p.1.val + q.1.val) + abf := (add_abf _).symm
            _ = (p.1.val + q.1.val) + (p.2.1.val + q.2.1.val) := by
              rw [← heq, ZeroMul.add_val_eq_mul_val]
            _ = (p.1.val + p.2.1.val) + (q.1.val + q.2.1.val) := add_add_add_comm _ _ _ _
        · rw [MonoidProductMeadow.some_add_some_of_ne_zero hpq]
          change (p.1.val + q.1.val) + (p.2.1.val * q.2.1.val) =
            (p.1.val + p.2.1.val) + (q.1.val + q.2.1.val)
          rw [← ZeroMul.add_val_eq_mul_val, add_add_add_comm]
  map_mul' u v := by
    classical
    cases u with
    | none =>
      change abf = abf * _
      rw [abf_mul]
    | some p => cases v with
      | none =>
        change abf = _ * abf
        rw [mul_abf]
      | some q =>
        change (match (some p : DecompositionMeadow M) * some q with
            | none => abf
            | some r => r.1.val + r.2.1.val) =
          (p.1.val + p.2.1.val) * (q.1.val + q.2.1.val)
        have hp0 : 0 * p.1.val = 0 := by rw [p.1.zero_mul_val, ZeroMul.val_top]
        have hq0 : 0 * q.1.val = 0 := by rw [q.1.zero_mul_val, ZeroMul.val_top]
        have hmul : (p.1.val + p.2.1.val) * (q.1.val + q.2.1.val) =
            p.1.val * q.1.val + p.2.1.val * q.2.1.val := by
          have hpq2 : p.1.val * q.2.1.val = 0 * q.2.1.val := by
            calc p.1.val * q.2.1.val = p.1.val * (0 * q.2.1.val) := by rw [q.2.1.zero_mul_val]
              _ = (0 * p.1.val) * q.2.1.val := by ac_rfl
              _ = 0 * q.2.1.val := by rw [hp0]
          have hp2q : p.2.1.val * q.1.val = p.2.1.val * 0 := by
            calc p.2.1.val * q.1.val = (0 * p.2.1.val) * q.1.val := by rw [p.2.1.zero_mul_val]
              _ = p.2.1.val * (0 * q.1.val) := by ac_rfl
              _ = p.2.1.val * 0 := by rw [hq0]
          calc (p.1.val + p.2.1.val) * (q.1.val + q.2.1.val)
              = p.1.val * (q.1.val + q.2.1.val) + p.2.1.val * (q.1.val + q.2.1.val) :=
                right_distrib _ _ _
            _ = (p.1.val * q.1.val + p.1.val * q.2.1.val) +
                  (p.2.1.val * q.1.val + p.2.1.val * q.2.1.val) := by
              rw [left_distrib, left_distrib]
            _ = p.1.val * q.1.val + (0 * q.2.1.val + p.2.1.val * 0 + p.2.1.val * q.2.1.val) := by
              rw [hpq2, hp2q, add_assoc, add_assoc]
            _ = p.1.val * q.1.val + (q.2.1.val + p.2.1.val + p.2.1.val * q.2.1.val) := by
              rw [q.2.1.zero_mul_val, mul_comm p.2.1.val 0, p.2.1.zero_mul_val]
            _ = p.1.val * q.1.val + (p.2.1.val * q.2.1.val + p.2.1.val * q.2.1.val) := by
              rw [add_comm q.2.1.val p.2.1.val, ZeroMul.add_val_eq_mul_val]
            _ = p.1.val * q.1.val + p.2.1.val * q.2.1.val := by
              have hself : p.2.1.val * q.2.1.val + p.2.1.val * q.2.1.val =
                  p.2.1.val * q.2.1.val := (p.2.1 * q.2.1).add_self_val
              rw [hself]
        by_cases hpq : p.2.1 * q.2.1 = 0
        · rw [MonoidProductMeadow.some_mul_some_of_eq_zero hpq]
          have heq : p.2.1.val * q.2.1.val = abf := congrArg ZeroMul.val hpq
          rw [hmul, heq, add_abf]
        · rw [MonoidProductMeadow.some_mul_some_of_ne_zero hpq]
          exact hmul.symm

@[simp] theorem decompositionHom_none : decompositionHom M none = abf := rfl

@[simp] theorem decompositionHom_some (p : Fiber M ⊤ × {e : ZeroMul M // e ≠ ⊥}) :
    decompositionHom M (some p) = p.1.val + p.2.1.val := rfl

@[simp] theorem decompositionHom_abf : decompositionHom M abf = abf := rfl

/-- `decompositionHom M` is injective on `ZeroMul (DecompositionMeadow M)`. -/
theorem zeroMul_map_decompositionHom_injective :
    Function.Injective (ZeroMul.map (decompositionHom M)) := by
  intro d₁ d₂ hd
  rcases d₁ with ⟨z₁, hz₁⟩
  rcases d₂ with ⟨z₂, hz₂⟩
  have hval : decompositionHom M z₁ = decompositionHom M z₂ := congrArg ZeroMul.val hd
  apply ZeroMul.ext
  cases z₁ with
  | none => cases z₂ with
    | none => rfl
    | some q =>
      have hq : q.1 = 0 := by
        have := MonoidProductMeadow.zero_mul_some (R := Fiber M ⊤) (S := ZeroMul M) q.1 q.2
        rw [hz₂] at this
        exact (Prod.mk.inj (Option.some.inj this)).1
      exfalso
      have hq0 : q.1.val = 0 := by rw [hq, Fiber.val_zero, ZeroMul.val_top]
      rw [decompositionHom_none, decompositionHom_some, hq0, zero_add] at hval
      exact q.2.2 (ZeroMul.ext hval.symm)
  | some p =>
    have hp : p.1 = 0 := by
      have := MonoidProductMeadow.zero_mul_some (R := Fiber M ⊤) (S := ZeroMul M) p.1 p.2
      rw [hz₁] at this
      exact (Prod.mk.inj (Option.some.inj this)).1
    cases z₂ with
    | none =>
      exfalso
      have hp0 : p.1.val = 0 := by rw [hp, Fiber.val_zero, ZeroMul.val_top]
      rw [decompositionHom_none, decompositionHom_some, hp0, zero_add] at hval
      exact p.2.2 (ZeroMul.ext hval)
    | some q =>
      have hq : q.1 = 0 := by
        have := MonoidProductMeadow.zero_mul_some (R := Fiber M ⊤) (S := ZeroMul M) q.1 q.2
        rw [hz₂] at this
        exact (Prod.mk.inj (Option.some.inj this)).1
      have hp0 : p.1.val = 0 := by rw [hp, Fiber.val_zero, ZeroMul.val_top]
      have hq0 : q.1.val = 0 := by rw [hq, Fiber.val_zero, ZeroMul.val_top]
      rw [decompositionHom_some, decompositionHom_some, hp0, hq0, zero_add, zero_add] at hval
      exact congrArg some (Prod.ext (hp.trans hq.symm) (Subtype.ext (ZeroMul.ext hval)))

/-- `decompositionHom M : DecompositionMeadow M → M` is surjective if and only if `M` is flasque
(`line 586`). -/
theorem decompositionHom_surjective_iff :
    Function.Surjective (decompositionHom M) ↔ IsFlasque M := by
  rw [isFlasque_iff_forall_exists_zero_mul_eq_zero_add]
  refine ⟨fun hsurj y ↦ ?_, fun hflasque y ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj y
    cases z with
    | none =>
      refine ⟨0, zero_mul_zero, ?_⟩
      rw [decompositionHom_none] at hz
      rw [← hz, zero_add, zero_mul_abf]
    | some p =>
      refine ⟨p.1.val, by rw [p.1.zero_mul_val, ZeroMul.val_top], ?_⟩
      rw [decompositionHom_some] at hz
      have h0y : 0 * y = p.2.1.val := by
        rw [← hz, zero_mul_add, ← zero_mul_add_zero_mul, p.1.zero_mul_val, ZeroMul.val_top,
          zero_add, p.2.1.zero_mul_val]
      rw [h0y, hz]
  · by_cases hy : zeroMulOf y = ⊥
    · refine ⟨none, ?_⟩
      have hy0 : 0 * y = abf := by
        rw [← val_zeroMulOf, hy, ZeroMul.val_bot]
      have hy_abf : y = abf := by
        calc y = 0 * y + y := (zero_mul_add_self y).symm
          _ = abf + y := by rw [hy0]
          _ = abf := abf_add y
      rw [decompositionHom_none, hy_abf]
    · obtain ⟨x, hx0, hxy⟩ := hflasque y
      refine ⟨some (⟨x, by rw [hx0, ZeroMul.val_top]⟩, ⟨zeroMulOf y, hy⟩), ?_⟩
      rw [decompositionHom_some]
      exact hxy.symm

/-- When `M` is a flasque common meadow, quotienting `DecompositionMeadow M` by the restricted
kernel of `decompositionHom M` recovers `M` up to pre-meadow isomorphism (`line 586`). -/
noncomputable def quotientRkerDecompositionHomEquiv (hF : IsFlasque M) :
    PreMeadowEquiv
      ((PreMeadowHom.rker (decompositionHom M)
        (zeroMul_map_decompositionHom_injective M)
        (decompositionHom_abf M)).Quotient)
      M :=
  PreMeadowHom.quotientRkerEquiv (decompositionHom M)
    ((decompositionHom_surjective_iff M).mpr hF)
    (zeroMul_map_decompositionHom_injective M)

/-- When `M` is a flasque common meadow whose top fiber `Fiber M ⊤` is a field,
`decompositionHom M` is a pre-meadow isomorphism `DecompositionMeadow M ≃ₘ M` (`Theorem 3.8`). -/
noncomputable def decompositionEquivOfIsFieldFiberTop (hF : IsFlasque M)
    (hField : IsField (Fiber M ⊤)) :
    PreMeadowEquiv (DecompositionMeadow M) M :=
  PreMeadowEquiv.ofBijective (decompositionHom M)
    ⟨fun u v huv ↦ by
      cases u with
      | none => cases v with
        | none => rfl
        | some q =>
          exfalso
          rw [decompositionHom_none, decompositionHom_some] at huv
          have h0 : abf = q.2.1.val := by
            calc abf = 0 * abf := zero_mul_abf.symm
              _ = 0 * (q.1.val + q.2.1.val) := by rw [huv]
              _ = q.2.1.val := by
                rw [zero_mul_add, ← zero_mul_add_zero_mul, q.1.zero_mul_val, ZeroMul.val_top,
                  zero_add, q.2.1.zero_mul_val]
          exact q.2.2 (ZeroMul.ext h0.symm)
      | some p => cases v with
        | none =>
          exfalso
          rw [decompositionHom_none, decompositionHom_some] at huv
          have h0 : p.2.1.val = abf := by
            calc p.2.1.val = 0 * (p.1.val + p.2.1.val) := by
                  rw [zero_mul_add, ← zero_mul_add_zero_mul, p.1.zero_mul_val, ZeroMul.val_top,
                    zero_add, p.2.1.zero_mul_val]
              _ = 0 * abf := by rw [huv]
              _ = abf := zero_mul_abf
          exact p.2.2 (ZeroMul.ext h0)
        | some q =>
          rw [decompositionHom_some, decompositionHom_some] at huv
          have heq_e : p.2.1 = q.2.1 := by
            ext
            calc p.2.1.val = 0 * (p.1.val + p.2.1.val) := by
                  rw [zero_mul_add, ← zero_mul_add_zero_mul, p.1.zero_mul_val, ZeroMul.val_top,
                    zero_add, p.2.1.zero_mul_val]
              _ = 0 * (q.1.val + q.2.1.val) := by rw [huv]
              _ = q.2.1.val := by
                rw [zero_mul_add, ← zero_mul_add_zero_mul, q.1.zero_mul_val, ZeroMul.val_top,
                  zero_add, q.2.1.zero_mul_val]
          have heq_sub : p.2 = q.2 := Subtype.ext heq_e
          have hinj := (hF.bijective_transitionMap_of_isField_fiberTop hField p.2.2).1
          have htr : transitionMap (le_top : p.2.1 ≤ ⊤) p.1 =
              transitionMap (le_top : p.2.1 ≤ ⊤) q.1 := by
            ext
            change p.1.val + p.2.1.val = q.1.val + p.2.1.val
            exact huv.trans (congrArg (q.1.val + ·) (congrArg ZeroMul.val heq_e).symm)
          congr 1
          exact Prod.ext (hinj htr) heq_sub,
     (decompositionHom_surjective_iff M).mpr hF⟩

/-- The pre-meadow isomorphism `decompositionEquivOfIsFieldFiberTop M hF hField` also preserves
common-meadow inverses (`Theorem 3.8`). -/
theorem decompositionEquivOfIsFieldFiberTop_map_inv (hF : IsFlasque M)
    (hField : IsField (Fiber M ⊤)) (z : DecompositionMeadow M) :
    decompositionEquivOfIsFieldFiberTop M hF hField z⁻¹ =
      (decompositionEquivOfIsFieldFiberTop M hF hField z)⁻¹ :=
  PreMeadowEquiv.map_inv (decompositionEquivOfIsFieldFiberTop M hF hField) z

end Decomposition

end PreMeadow

end Papers.arxiv_2407_08375
