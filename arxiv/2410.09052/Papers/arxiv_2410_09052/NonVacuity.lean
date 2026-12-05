module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On $z$-ideals and
   $z$-closure operations of semirings, I", arXiv:2410.09052, https://arxiv.org/abs/2410.09052.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09052.DistinguishedZIdeals
public import Papers.arxiv_2410_09052.IrreducibleAndNoetherian
public import Papers.arxiv_2410_09052.ZIdeals

/-!
# Intended-Domain Non-Vacuity and Separation Benchmarks

This module verifies that the hypothesis bundles of the main theorems in
`Papers.arxiv_2410_09052` are jointly satisfiable on genuine, non-degenerate commutative rings
and non-ring commutative semirings, and that the distinguished ideal classes are non-trivially
separated:

1. **Non-domain, non-field commutative ring witness (`ℚ × ℚ`)**: `ℚ × ℚ` is a nontrivial
   commutative ring with zero divisors that is simultaneously a bzi-semiring
   (`Ring.IsBZISemiring (ℚ × ℚ)`), arithmetical (`IsArithmetical (ℚ × ℚ)`), $z$-Noetherian
   (`IsZNoetherian (ℚ × ℚ)`), and semisimple (`IsSemisimple (ℚ × ℚ)`). Its two coordinate
   ideals are distinct proper nonzero $z$-maximal, $z$-prime, and $z$-strongly irreducible ideals,
   while `⊥` is a reducible $z$-semiprime and $z$-radical ideal that is not $z$-prime.
2. **Non-ring, non-semisimple commutative semiring witness
   (`UnitIntervalSemiring × UnitIntervalSemiring`)**: `UnitIntervalSemiring × UnitIntervalSemiring`
   is a genuine non-ring commutative semiring (`¬ ∃ x, (1 : _) + x = 0`) that is a bzi-semiring,
   is not semisimple (`¬ IsSemisimple _`), possesses two distinct $z$-maximal ideals, and admits a
   proper nonzero ideal `{x | x.1 = 0}` that is not a $z$-ideal.
3. **Non-bzi $z$-Noetherian arithmetical domain witness (`ℤ`)**: over `ℤ`, `Ideal.span {(2 : ℤ)}`
   is $z$-maximal, $z$-prime, and $z$-strongly irreducible, while `⊥` is $z$-prime and
   `Ideal.span {(4 : ℤ)}` is not a $z$-ideal.

## Main declarations

- `ratProd_joint_witness`: joint satisfiability of `Ring.IsBZISemiring`, `IsArithmetical`,
  `IsZNoetherian`, `IsSemisimple`, distinct proper nonzero $z$-prime / $z$-maximal / $z$-strongly
  irreducible ideals, and reducible $z$-semiprime / $z$-radical `⊥` on `ℚ × ℚ`.
- `unitIntervalProd_semiring_witness`: joint satisfiability on the genuine non-ring semiring
  `UnitIntervalSemiring × UnitIntervalSemiring`, separating $z$-ideals from non-$z$-ideals.
- `int_zNoetherian_arithmetical_witness`: joint satisfiability of `IsZNoetherian ℤ`,
  `IsArithmetical ℤ`, `IsSemisimple ℤ`, and `¬ Ring.IsBZISemiring ℤ`.

## Source correspondence

- Intended-domain consistency and separation benchmarks for Sections `\label{prlm}`,
  and `\label{sczi}` of Amartya Goswami, *"On $z$-ideals and $z$-closure operations of semirings,
  I"*, `arXiv:2410.09052`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_09052

private lemma ideal_ratProd_eq_cases (I : Ideal (ℚ × ℚ)) :
    I = ⊥ ∨ I = RingHom.ker (RingHom.fst ℚ ℚ) ∨
      I = RingHom.ker (RingHom.snd ℚ ℚ) ∨ I = ⊤ := by
  by_cases h1 : ∃ x ∈ I, x.1 ≠ 0
  · obtain ⟨x, hxI, hx1⟩ := h1
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ I := by
      have hmul : ((x.1⁻¹, (0 : ℚ)) * x) = ((1 : ℚ), (0 : ℚ)) := by
        ext <;> simp [inv_mul_cancel₀ hx1]
      exact hmul ▸ I.mul_mem_left (x.1⁻¹, 0) hxI
    by_cases h2 : ∃ y ∈ I, y.2 ≠ 0
    · obtain ⟨y, hyI, hy2⟩ := h2
      have h01 : ((0 : ℚ), (1 : ℚ)) ∈ I := by
        have hmul : (((0 : ℚ), y.2⁻¹) * y) = ((0 : ℚ), (1 : ℚ)) := by
          ext <;> simp [inv_mul_cancel₀ hy2]
        exact hmul ▸ I.mul_mem_left (0, y.2⁻¹) hyI
      have htop : (1 : ℚ × ℚ) ∈ I := by
        have hsum : ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) = (1 : ℚ × ℚ) := by
          ext <;> simp
        exact hsum ▸ I.add_mem h10 h01
      exact Or.inr (Or.inr (Or.inr (Ideal.eq_top_of_isUnit_mem I htop isUnit_one)))
    · push Not at h2
      refine Or.inr (Or.inr (Or.inl (le_antisymm (fun z hzI ↦ h2 z hzI) fun z hzKer ↦ ?_)))
      rw [RingHom.mem_ker, RingHom.coe_snd] at hzKer
      have hmul : ((z.1, (0 : ℚ)) * ((1 : ℚ), (0 : ℚ))) = z := by
        ext <;> simp [hzKer]
      exact hmul ▸ I.mul_mem_left (z.1, 0) h10
  · push Not at h1
    by_cases h2 : ∃ y ∈ I, y.2 ≠ 0
    · obtain ⟨y, hyI, hy2⟩ := h2
      have h01 : ((0 : ℚ), (1 : ℚ)) ∈ I := by
        have hmul : (((0 : ℚ), y.2⁻¹) * y) = ((0 : ℚ), (1 : ℚ)) := by
          ext <;> simp [inv_mul_cancel₀ hy2]
        exact hmul ▸ I.mul_mem_left (0, y.2⁻¹) hyI
      refine Or.inr (Or.inl (le_antisymm (fun z hzI ↦ h1 z hzI) fun z hzKer ↦ ?_))
      rw [RingHom.mem_ker, RingHom.coe_fst] at hzKer
      have hmul : (((0 : ℚ), z.2) * ((0 : ℚ), (1 : ℚ))) = z := by
        ext <;> simp [hzKer]
      exact hmul ▸ I.mul_mem_left (0, z.2) h01
    · push Not at h2
      refine Or.inl (eq_bot_iff.mpr fun z hzI ↦ ?_)
      ext <;> simp [h1 z hzI, h2 z hzI]

private lemma ratProd_fstKer_isMaximal : (RingHom.ker (RingHom.fst ℚ ℚ)).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J x hle hxKer hxJ ↦ ?_⟩
  · rw [RingHom.mem_ker, RingHom.coe_fst, Prod.fst_one] at h1
    exact one_ne_zero h1
  · rw [RingHom.mem_ker, RingHom.coe_fst] at hxKer
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ J := by
      have hmul : ((x.1⁻¹, (0 : ℚ)) * x) = ((1 : ℚ), (0 : ℚ)) := by
        ext <;> simp [inv_mul_cancel₀ hxKer]
      exact hmul ▸ J.mul_mem_left (x.1⁻¹, 0) hxJ
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ J :=
      hle (by rw [RingHom.mem_ker, RingHom.coe_fst])
    have hsum : ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) = (1 : ℚ × ℚ) := by
      ext <;> simp
    exact hsum ▸ J.add_mem h10 h01

private lemma ratProd_sndKer_isMaximal : (RingHom.ker (RingHom.snd ℚ ℚ)).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J x hle hxKer hxJ ↦ ?_⟩
  · rw [RingHom.mem_ker, RingHom.coe_snd, Prod.snd_one] at h1
    exact one_ne_zero h1
  · rw [RingHom.mem_ker, RingHom.coe_snd] at hxKer
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ J := by
      have hmul : (((0 : ℚ), x.2⁻¹) * x) = ((0 : ℚ), (1 : ℚ)) := by
        ext <;> simp [inv_mul_cancel₀ hxKer]
      exact hmul ▸ J.mul_mem_left (0, x.2⁻¹) hxJ
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ J :=
      hle (by rw [RingHom.mem_ker, RingHom.coe_snd])
    have hsum : ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) = (1 : ℚ × ℚ) := by
      ext <;> simp
    exact hsum ▸ J.add_mem h10 h01

/-- Joint intended-domain witness on `ℚ × ℚ`: a non-domain, non-field commutative ring that is
simultaneously a bzi-semiring, arithmetical, $z$-Noetherian, and semisimple, with distinct proper
nonzero $z$-maximal (hence $z$-prime and $z$-strongly irreducible) ideals `P₁, P₂` whose
intersection `⊥` is $z$-semiprime and $z$-radical without being $z$-prime. -/
theorem ratProd_joint_witness :
    Ring.IsBZISemiring (ℚ × ℚ) ∧
      IsArithmetical (ℚ × ℚ) ∧
      IsZNoetherian (ℚ × ℚ) ∧
      IsSemisimple (ℚ × ℚ) ∧
      ∃ P₁ P₂ : Ideal (ℚ × ℚ),
        P₁ ≠ P₂ ∧ P₁ ≠ ⊥ ∧ P₂ ≠ ⊥ ∧
        P₁.IsZMaximal ∧ P₂.IsZMaximal ∧
        P₁.IsZPrime ∧ P₂.IsZPrime ∧
        IsZStronglyIrreducible P₁ ∧ IsZStronglyIrreducible P₂ ∧
        P₁ ⊓ P₂ = ⊥ ∧
        (⊥ : Ideal (ℚ × ℚ)).IsZSemiprime ∧
        (⊥ : Ideal (ℚ × ℚ)).IsZRadical ∧
        ¬ (⊥ : Ideal (ℚ × ℚ)).IsZPrime := by
  have hvnr : Ring.IsVonNeumannRegular (ℚ × ℚ) := ⟨fun x ↦ by
    refine ⟨(x.1⁻¹, x.2⁻¹), ?_⟩
    ext
    · by_cases hx1 : x.1 = 0
      · simp [hx1]
      · simp [mul_inv_cancel₀ hx1]
    · by_cases hx2 : x.2 = 0
      · simp [hx2]
      · simp [mul_inv_cancel₀ hx2]⟩
  have hbzi : Ring.IsBZISemiring (ℚ × ℚ) := Ring.IsBZISemiring.of_isVonNeumannRegular
  have harith : IsArithmetical (ℚ × ℚ) := by
    intro A B C
    rcases ideal_ratProd_eq_cases A with rfl | rfl | rfl | rfl <;>
      rcases ideal_ratProd_eq_cases B with rfl | rfl | rfl | rfl <;>
      rcases ideal_ratProd_eq_cases C with rfl | rfl | rfl | rfl <;>
      simp
  have hznoeth : IsZNoetherian (ℚ × ℚ) := by
    rw [isZNoetherian_iff_monotone_stabilizes]
    intro f _ hfMono
    let P₁ := RingHom.ker (RingHom.fst ℚ ℚ)
    let P₂ := RingHom.ker (RingHom.snd ℚ ℚ)
    have hcase : ∀ n, f n = ⊥ ∨ f n = P₁ ∨ f n = P₂ ∨ f n = ⊤ :=
      fun n ↦ ideal_ratProd_eq_cases (f n)
    by_cases htop : ∃ n, f n = ⊤
    · obtain ⟨n, hn⟩ := htop
      exact ⟨n, fun m hnm ↦ le_antisymm (hfMono hnm) (hn.symm ▸ le_top)⟩
    · push Not at htop
      by_cases hp1 : ∃ n, f n = P₁
      · obtain ⟨n, hn⟩ := hp1
        refine ⟨n, fun m hnm ↦ ?_⟩
        rcases hcase m with hm | hm | hm | hm
        · have h01 : ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) := by
            rw [← hm]
            exact hfMono hnm (hn ▸ (RingHom.mem_ker.mpr rfl : ((0 : ℚ), (1 : ℚ)) ∈ P₁))
          rw [Ideal.mem_bot] at h01
          exact absurd (congrArg Prod.snd h01) one_ne_zero
        · exact hn.trans hm.symm
        · have h01 : ((0 : ℚ), (1 : ℚ)) ∈ P₂ := by
            rw [← hm]
            exact hfMono hnm (hn ▸ (RingHom.mem_ker.mpr rfl : ((0 : ℚ), (1 : ℚ)) ∈ P₁))
          rw [RingHom.mem_ker, RingHom.coe_snd] at h01
          exact absurd h01 one_ne_zero
        · exact absurd hm (htop m)
      · push Not at hp1
        by_cases hp2 : ∃ n, f n = P₂
        · obtain ⟨n, hn⟩ := hp2
          refine ⟨n, fun m hnm ↦ ?_⟩
          rcases hcase m with hm | hm | hm | hm
          · have h10 : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) := by
              rw [← hm]
              exact hfMono hnm (hn ▸ (RingHom.mem_ker.mpr rfl : ((1 : ℚ), (0 : ℚ)) ∈ P₂))
            rw [Ideal.mem_bot] at h10
            exact absurd (congrArg Prod.fst h10) one_ne_zero
          · exact absurd hm (hp1 m)
          · exact hn.trans hm.symm
          · exact absurd hm (htop m)
        · push Not at hp2
          refine ⟨0, fun m _ ↦ ?_⟩
          have h0 : f 0 = ⊥ := (hcase 0).resolve_right fun h ↦
            h.elim (hp1 0) fun h' ↦ h'.elim (hp2 0) (htop 0)
          have hm : f m = ⊥ := (hcase m).resolve_right fun h ↦
            h.elim (hp1 m) fun h' ↦ h'.elim (hp2 m) (htop m)
          exact h0.trans hm.symm
  let P₁ := RingHom.ker (RingHom.fst ℚ ℚ)
  let P₂ := RingHom.ker (RingHom.snd ℚ ℚ)
  have hP₁_max : P₁.IsMaximal := ratProd_fstKer_isMaximal
  have hP₂_max : P₂.IsMaximal := ratProd_sndKer_isMaximal
  have hinf : P₁ ⊓ P₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    ext <;> simp [P₁, P₂] at hx1 hx2 <;> simp [hx1, hx2]
  have hsemi : IsSemisimple (ℚ × ℚ) := by
    rw [isSemisimple_iff, eq_bot_iff, ← hinf]
    exact le_inf (jacobsonRadical_le_of_isMaximal hP₁_max)
      (jacobsonRadical_le_of_isMaximal hP₂_max)
  have hP₁_zmax : P₁.IsZMaximal := isZMaximal_iff_isMaximal'.mpr hP₁_max
  have hP₂_zmax : P₂.IsZMaximal := isZMaximal_iff_isMaximal'.mpr hP₂_max
  have hP₁_zp : P₁.IsZPrime :=
    isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hP₁_max.isPrime, hP₁_max.isZIdeal⟩
  have hP₂_zp : P₂.IsZPrime :=
    isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hP₂_max.isPrime, hP₂_max.isZIdeal⟩
  have hP₁_zsi : IsZStronglyIrreducible P₁ := isZPrime_isZStronglyIrreducible hP₁_zp
  have hP₂_zsi : IsZStronglyIrreducible P₂ := isZPrime_isZStronglyIrreducible hP₂_zp
  have hbot_z : (⊥ : Ideal (ℚ × ℚ)).IsZIdeal := bot_isZIdeal_of_isSemisimple hsemi
  have hbot_sp : (⊥ : Ideal (ℚ × ℚ)).IsZSemiprime := by
    refine (isZSemiprime_tfae hbot_z bot_ne_top).out 2 1 |>.mp ?_
    refine ⟨{P₁, P₂}, fun P hP ↦ ?_, ?_⟩
    · rcases hP with rfl | rfl <;> assumption
    · rw [sInf_pair, hinf]
  have hbot_rad : (⊥ : Ideal (ℚ × ℚ)).IsZRadical :=
    (isZSemiprime_iff_ne_top_and_isZRadical hbot_z).mp hbot_sp |>.2
  have hbot_not_zp : ¬ (⊥ : Ideal (ℚ × ℚ)).IsZPrime := by
    intro hzp
    have hprime := (isZPrime_iff_isPrime_and_isZIdeal.mp hzp).1
    have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) := by
      rw [Ideal.mem_bot]
      ext <;> simp
    rcases hprime.mem_or_mem hmul with h1 | h2
    · rw [Ideal.mem_bot] at h1
      exact one_ne_zero (congrArg Prod.fst h1)
    · rw [Ideal.mem_bot] at h2
      exact one_ne_zero (congrArg Prod.snd h2)
  refine ⟨hbzi, harith, hznoeth, hsemi, P₁, P₂, ?_, ?_, ?_, hP₁_zmax, hP₂_zmax,
    hP₁_zp, hP₂_zp, hP₁_zsi, hP₂_zsi, hinf, hbot_sp, hbot_rad, hbot_not_zp⟩
  · intro heq
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ P₂ := by
      rw [← heq]
      exact RingHom.mem_ker.mpr rfl
    rw [RingHom.mem_ker, RingHom.coe_snd] at h01
    exact one_ne_zero h01
  · intro hbot
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) :=
      hbot ▸ (RingHom.mem_ker.mpr rfl : ((0 : ℚ), (1 : ℚ)) ∈ P₁)
    rw [Ideal.mem_bot] at h01
    exact one_ne_zero (congrArg Prod.snd h01)
  · intro hbot
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) :=
      hbot ▸ (RingHom.mem_ker.mpr rfl : ((1 : ℚ), (0 : ℚ)) ∈ P₂)
    rw [Ideal.mem_bot] at h10
    exact one_ne_zero (congrArg Prod.fst h10)

/-- Non-ring, non-semisimple bzi-semiring witness on `UnitIntervalSemiring × UnitIntervalSemiring`:
no element has an additive inverse for `1`, the Jacobson radical is nonzero, every basic $z$-ideal
is idempotent (`Ring.IsBZISemiring`), there are two distinct $z$-maximal ideals, and the proper
nonzero ideal `{x | x.1 = 0}` is not a $z$-ideal. -/
theorem unitIntervalProd_semiring_witness :
    (¬ ∃ x : UnitIntervalSemiring × UnitIntervalSemiring, (1 : _) + x = 0) ∧
      Ring.IsBZISemiring (UnitIntervalSemiring × UnitIntervalSemiring) ∧
      ¬ IsSemisimple (UnitIntervalSemiring × UnitIntervalSemiring) ∧
      ∃ M₁ M₂ J : Ideal (UnitIntervalSemiring × UnitIntervalSemiring),
        M₁ ≠ M₂ ∧ M₁.IsZMaximal ∧ M₂.IsZMaximal ∧
        J ≠ ⊥ ∧ J ≠ ⊤ ∧ ¬ J.IsZIdeal := by
  let S := UnitIntervalSemiring × UnitIntervalSemiring
  have hnot_ring : ¬ ∃ x : S, (1 : S) + x = 0 := by
    rintro ⟨x, hx⟩
    have h1 : max (1 : ℝ) x.1.1 = 0 := congrArg (fun p : S ↦ p.1.1) hx
    have hge : (1 : ℝ) ≤ max (1 : ℝ) x.1.1 := le_max_left 1 x.1.1
    linarith
  let M₁ : Ideal S :=
    { carrier := { x : S | x.1.1 < 1 }
      zero_mem' := by change (0 : ℝ) < 1; norm_num
      add_mem' := fun {a b} ha hb ↦ by
        change max a.1.1 b.1.1 < 1
        exact max_lt ha hb
      smul_mem' := fun c {a} ha ↦ by
        change c.1.1 * a.1.1 < 1
        exact (mul_le_of_le_one_left a.1.2.1 c.1.2.2).trans_lt ha }
  let M₂ : Ideal S :=
    { carrier := { x : S | x.2.1 < 1 }
      zero_mem' := by change (0 : ℝ) < 1; norm_num
      add_mem' := fun {a b} ha hb ↦ by
        change max a.2.1 b.2.1 < 1
        exact max_lt ha hb
      smul_mem' := fun c {a} ha ↦ by
        change c.2.1 * a.2.1 < 1
        exact (mul_le_of_le_one_left a.2.2.1 c.2.2.2).trans_lt ha }
  have hM₁_max : M₁.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ lt_irrefl (1 : ℝ) h1, fun K x hMK hxM hxK ↦ ?_⟩
    have hx1 : x.1 = 1 := UnitIntervalSemiring.ext (le_antisymm x.1.2.2 (not_lt.mp hxM))
    have h10 : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) ∈ K := by
      have hmul : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) * x =
          ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) := by
        ext
        · change (1 : ℝ) * x.1.1 = 1
          rw [one_mul, hx1, UnitIntervalSemiring.val_one]
        · change (0 : ℝ) * x.2.1 = 0
          rw [zero_mul]
      exact hmul ▸ K.mul_mem_left (1, 0) hxK
    have h01 : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈ K :=
      hMK (by change (0 : ℝ) < 1; norm_num)
    have hsum : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) +
        ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) = (1 : S) := by
      ext <;> simp
    exact hsum ▸ K.add_mem h10 h01
  have hM₂_max : M₂.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ lt_irrefl (1 : ℝ) h1, fun K x hMK hxM hxK ↦ ?_⟩
    have hx2 : x.2 = 1 := UnitIntervalSemiring.ext (le_antisymm x.2.2.2 (not_lt.mp hxM))
    have h01 : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈ K := by
      have hmul : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) * x =
          ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) := by
        ext
        · change (0 : ℝ) * x.1.1 = 0
          rw [zero_mul]
        · change (1 : ℝ) * x.2.1 = 1
          rw [one_mul, hx2, UnitIntervalSemiring.val_one]
      exact hmul ▸ K.mul_mem_left (0, 1) hxK
    have h10 : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) ∈ K :=
      hMK (by change (0 : ℝ) < 1; norm_num)
    have hsum : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) +
        ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) = (1 : S) := by
      ext <;> simp
    exact hsum ▸ K.add_mem h10 h01
  have hMax_eq : ∀ M : Ideal S, M.IsMaximal → M = M₁ ∨ M = M₂ := by
    intro M hM
    by_cases h1 : ∀ x ∈ M, x.1.1 < 1
    · exact Or.inl (hM.eq_of_le hM₁_max.ne_top h1)
    · push Not at h1
      obtain ⟨x, hxM, hx1⟩ := h1
      have h10 : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) ∈ M := by
        have hx1' : x.1 = 1 := UnitIntervalSemiring.ext (le_antisymm x.1.2.2 hx1)
        have hmul : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) * x =
            ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) := by
          ext
          · change (1 : ℝ) * x.1.1 = 1
            rw [one_mul, hx1', UnitIntervalSemiring.val_one]
          · change (0 : ℝ) * x.2.1 = 0
            rw [zero_mul]
        exact hmul ▸ M.mul_mem_left (1, 0) hxM
      refine Or.inr (hM.eq_of_le hM₂_max.ne_top fun y hyM ↦ ?_)
      by_contra hy2
      have hy2' : y.2 = 1 := UnitIntervalSemiring.ext (le_antisymm y.2.2.2 (not_lt.mp hy2))
      have h01 : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈ M := by
        have hmul : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) * y =
            ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) := by
          ext
          · change (0 : ℝ) * y.1.1 = 0
            rw [zero_mul]
          · change (1 : ℝ) * y.2.1 = 1
            rw [one_mul, hy2', UnitIntervalSemiring.val_one]
        exact hmul ▸ M.mul_mem_left (0, 1) hyM
      have hsum : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) +
          ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) = (1 : S) := by
        ext <;> simp
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M (hsum ▸ M.add_mem h10 h01) isUnit_one)
  have hbzi : Ring.IsBZISemiring S := by
    rw [Ring.isBZISemiring_iff]
    intro x
    refine le_antisymm (pow_two (Ideal.maximalIdealInter x) ▸ Ideal.mul_le_inf.trans inf_le_left)
      fun y hy ↦ ?_
    have hy_mem : ∀ M : Ideal S, M.IsMaximal → x ∈ M → y ∈ M :=
      fun M hM hxM ↦ Ideal.mem_maximalIdealInter_iff.mp hy hM hxM
    rcases lt_or_ge x.1.1 1 with hx1 | hx1 <;> rcases lt_or_ge x.2.1 1 with hx2 | hx2
    · have hy1 : y.1.1 < 1 := hy_mem M₁ hM₁_max hx1
      have hy2 : y.2.1 < 1 := hy_mem M₂ hM₂_max hx2
      let u : UnitIntervalSemiring :=
        ⟨Real.sqrt y.1.1, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.1.2.2⟩
      let v : UnitIntervalSemiring :=
        ⟨Real.sqrt y.2.1, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.2.2.2⟩
      have huv_mem : (u, v) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM _
        rcases hMax_eq M hM with rfl | rfl
        · change Real.sqrt y.1.1 < 1
          exact (Real.sqrt_lt' one_pos).mpr (by simpa using hy1)
        · change Real.sqrt y.2.1 < 1
          exact (Real.sqrt_lt' one_pos).mpr (by simpa using hy2)
      have huv_sq : (u, v) * (u, v) = y := by
        ext
        · change Real.sqrt y.1.1 * Real.sqrt y.1.1 = y.1.1
          exact Real.mul_self_sqrt y.1.2.1
        · change Real.sqrt y.2.1 * Real.sqrt y.2.1 = y.2.1
          exact Real.mul_self_sqrt y.2.2.1
      rw [pow_two, ← huv_sq]
      exact Ideal.mul_mem_mul huv_mem huv_mem
    · have hy1 : y.1.1 < 1 := hy_mem M₁ hM₁_max hx1
      have h0y_mem : ((0 : UnitIntervalSemiring), y.2) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · change (0 : ℝ) < 1; norm_num
        · exact absurd hxM (not_lt.mpr hx2)
      have h01_mem : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈
          Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · change (0 : ℝ) < 1; norm_num
        · exact absurd hxM (not_lt.mpr hx2)
      let u : UnitIntervalSemiring :=
        ⟨Real.sqrt y.1.1, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.1.2.2⟩
      have hu0_mem : (u, (0 : UnitIntervalSemiring)) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · change Real.sqrt y.1.1 < 1
          exact (Real.sqrt_lt' one_pos).mpr (by simpa using hy1)
        · exact absurd hxM (not_lt.mpr hx2)
      have hy_eq : (u, (0 : UnitIntervalSemiring)) * (u, (0 : UnitIntervalSemiring)) +
          ((0 : UnitIntervalSemiring), y.2) *
            ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) = y := by
        ext
        · change max (Real.sqrt y.1.1 * Real.sqrt y.1.1) (0 * 0) = y.1.1
          rw [Real.mul_self_sqrt y.1.2.1, mul_zero, max_eq_left y.1.2.1]
        · change max ((0 : ℝ) * 0) (y.2.1 * 1) = y.2.1
          rw [mul_zero, mul_one, max_eq_right y.2.2.1]
      rw [pow_two, ← hy_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hu0_mem hu0_mem)
        (Ideal.mul_mem_mul h0y_mem h01_mem)
    · have hy2 : y.2.1 < 1 := hy_mem M₂ hM₂_max hx2
      have hy0_mem : (y.1, (0 : UnitIntervalSemiring)) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · exact absurd hxM (not_lt.mpr hx1)
        · change (0 : ℝ) < 1; norm_num
      have h10_mem : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) ∈
          Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · exact absurd hxM (not_lt.mpr hx1)
        · change (0 : ℝ) < 1; norm_num
      let v : UnitIntervalSemiring :=
        ⟨Real.sqrt y.2.1, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.2.2.2⟩
      have h0v_mem : ((0 : UnitIntervalSemiring), v) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · exact absurd hxM (not_lt.mpr hx1)
        · change Real.sqrt y.2.1 < 1
          exact (Real.sqrt_lt' one_pos).mpr (by simpa using hy2)
      have hy_eq : ((0 : UnitIntervalSemiring), v) * ((0 : UnitIntervalSemiring), v) +
          (y.1, (0 : UnitIntervalSemiring)) *
            ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) = y := by
        ext
        · change max ((0 : ℝ) * 0) (y.1.1 * 1) = y.1.1
          rw [mul_zero, mul_one, max_eq_right y.1.2.1]
        · change max (Real.sqrt y.2.1 * Real.sqrt y.2.1) (0 * 0) = y.2.1
          rw [Real.mul_self_sqrt y.2.2.1, mul_zero, max_eq_left y.2.2.1]
      rw [pow_two, ← hy_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul h0v_mem h0v_mem)
        (Ideal.mul_mem_mul hy0_mem h10_mem)
    · have hy_mem' : y ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · exact absurd hxM (not_lt.mpr hx1)
        · exact absurd hxM (not_lt.mpr hx2)
      have h1_mem : (1 : S) ∈ Ideal.maximalIdealInter x := by
        rw [Ideal.mem_maximalIdealInter_iff]
        intro M hM hxM
        rcases hMax_eq M hM with rfl | rfl
        · exact absurd hxM (not_lt.mpr hx1)
        · exact absurd hxM (not_lt.mpr hx2)
      have hy_eq : y * (1 : S) = y := mul_one y
      rw [pow_two, ← hy_eq]
      exact Ideal.mul_mem_mul hy_mem' h1_mem
  have hnot_semi : ¬ IsSemisimple S := by
    rw [isSemisimple_iff]
    intro hbot
    let half : UnitIntervalSemiring := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmem : (half, half) ∈ jacobsonRadical S := by
      rw [mem_jacobsonRadical_iff]
      intro M hM
      rcases hMax_eq M hM with rfl | rfl <;> (change (1 / 2 : ℝ) < 1; norm_num)
    rw [hbot, Ideal.mem_bot] at hmem
    have h12 : (1 / 2 : ℝ) = 0 := congrArg (fun p : S ↦ p.1.1) hmem
    norm_num at h12
  let J : Ideal S :=
    { carrier := { x : S | x.1 = 0 }
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b).1 = 0
        rw [Prod.fst_add, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change (c • a).1 = 0
        rw [smul_eq_mul, Prod.fst_mul, ha, mul_zero] }
  have hM₁_zmax : M₁.IsZMaximal := isZMaximal_iff_isMaximal'.mpr hM₁_max
  have hM₂_zmax : M₂.IsZMaximal := isZMaximal_iff_isMaximal'.mpr hM₂_max
  have hM_ne : M₁ ≠ M₂ := by
    intro heq
    have h10 : ((1 : UnitIntervalSemiring), (0 : UnitIntervalSemiring)) ∈ M₁ := by
      rw [heq]
      change (0 : ℝ) < 1; norm_num
    exact lt_irrefl (1 : ℝ) h10
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have h01 : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈ (⊥ : Ideal S) :=
      hbot ▸ (rfl : ((0 : UnitIntervalSemiring), (1 : UnitIntervalSemiring)) ∈ J)
    rw [Ideal.mem_bot] at h01
    have h10 : (1 : ℝ) = 0 := congrArg (fun p : S ↦ p.2.1) h01
    exact one_ne_zero h10
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ J := htop ▸ Submodule.mem_top
    have h10 : (1 : ℝ) = 0 := congrArg Subtype.val (h1 : (1 : UnitIntervalSemiring) = 0)
    exact one_ne_zero h10
  have hJ_not_z : ¬ J.IsZIdeal := by
    intro hJz
    let half : UnitIntervalSemiring := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmax : ∀ M : Ideal S, M.IsMaximal → (0 : S) ∈ M →
        (half, (0 : UnitIntervalSemiring)) ∈ M := by
      intro M hM _
      rcases hMax_eq M hM with rfl | rfl
      · change (1 / 2 : ℝ) < 1; norm_num
      · change (0 : ℝ) < 1; norm_num
    have hmem : (half, (0 : UnitIntervalSemiring)) ∈ J := hJz J.zero_mem hmax
    have h12 : (1 / 2 : ℝ) = 0 := congrArg Subtype.val (hmem : half = 0)
    norm_num at h12
  exact ⟨hnot_ring, hbzi, hnot_semi, M₁, M₂, J, hM_ne, hM₁_zmax, hM₂_zmax,
    hJ_ne_bot, hJ_ne_top, hJ_not_z⟩

private lemma gcd_lcm_dvd_lcm_gcd (a b c : ℕ) :
    Nat.gcd (Nat.lcm a b) (Nat.lcm a c) ∣ Nat.lcm a (Nat.gcd b c) := by
  by_cases ha : a = 0
  · subst ha
    simp
  have hd_pos : 0 < Nat.gcd a (Nat.gcd b c) :=
    Nat.pos_of_ne_zero fun h ↦ ha (Nat.gcd_eq_zero_iff.mp h).1
  have hd_ab : Nat.gcd a (Nat.gcd b c) ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hd_ac : Nat.gcd a (Nat.gcd b c) ∣ Nat.gcd a c :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hmul_ab : Nat.gcd (Nat.lcm a b) (Nat.lcm a c) * Nat.gcd a (Nat.gcd b c) ∣ a * b := by
    rw [← Nat.lcm_mul_gcd a b]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hd_ab
  have hmul_ac : Nat.gcd (Nat.lcm a b) (Nat.lcm a c) * Nat.gcd a (Nat.gcd b c) ∣ a * c := by
    rw [← Nat.lcm_mul_gcd a c]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hd_ac
  have hmul_dvd :
      Nat.gcd (Nat.lcm a b) (Nat.lcm a c) * Nat.gcd a (Nat.gcd b c) ∣
        Nat.lcm a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) := by
    conv_rhs => rw [Nat.lcm_mul_gcd, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hmul_ab hmul_ac
  exact Nat.dvd_of_mul_dvd_mul_right hd_pos hmul_dvd

private lemma int_prime_of_natPrime {p : ℕ} (hp : Nat.Prime p) : Prime (p : ℤ) := by
  refine ⟨Int.natCast_ne_zero.mpr hp.ne_zero, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases Int.isUnit_iff.mp hu with h1 | h1
    · have hp1 : p = 1 := Int.ofNat.inj (h1.trans (Nat.cast_one).symm)
      exact hp.ne_one hp1
    · have h0 : (0 : ℤ) ≤ p := Nat.cast_nonneg p
      linarith
  · have hp_dvd : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp hab
    rw [Int.natAbs_mul] at hp_dvd
    rcases hp.dvd_mul.mp hp_dvd with ha | hb
    · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
    · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

/-- Witness on `ℤ`: a $z$-Noetherian, arithmetical, semisimple commutative ring that is not a
bzi-semiring, where `Ideal.span {(2 : ℤ)}` is $z$-maximal, $z$-prime, and $z$-strongly irreducible,
while `⊥` is $z$-prime and `Ideal.span {(4 : ℤ)}` is not a $z$-ideal. -/
theorem int_zNoetherian_arithmetical_witness :
    IsZNoetherian ℤ ∧
      IsArithmetical ℤ ∧
      IsSemisimple ℤ ∧
      ¬ Ring.IsBZISemiring ℤ ∧
      (Ideal.span {(2 : ℤ)}).IsZMaximal ∧
      (Ideal.span {(2 : ℤ)}).IsZPrime ∧
      IsZStronglyIrreducible (Ideal.span {(2 : ℤ)}) ∧
      (⊥ : Ideal ℤ).IsZPrime ∧
      ¬ (Ideal.span {(4 : ℤ)}).IsZIdeal := by
  have hznoeth : IsZNoetherian ℤ := by
    rw [isZNoetherian_iff_monotone_stabilizes]
    intro f _ hfMono
    let M : ℕ → Submodule ℤ ℤ := fun n ↦ f n
    have hMmono : Monotone M := hfMono
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨M, hMmono⟩
    exact ⟨n, fun m hnm ↦ hn m hnm⟩
  have harith : IsArithmetical ℤ := by
    intro A B C
    refine le_antisymm ?_ le_inf_sup
    obtain ⟨a, rfl⟩ := Submodule.IsPrincipal.principal A
    obtain ⟨b, rfl⟩ := Submodule.IsPrincipal.principal B
    obtain ⟨c, rfl⟩ := Submodule.IsPrincipal.principal C
    intro x ⟨hxA, hxBC⟩
    change x ∈ Ideal.span {a} at hxA
    rw [Ideal.mem_span_singleton] at hxA
    change x ∈ Ideal.span {b} ⊔ Ideal.span {c} at hxBC
    have hBC_le : Ideal.span {b} ⊔ Ideal.span {c} ≤
        Ideal.span {(Nat.gcd b.natAbs c.natAbs : ℤ)} :=
      sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mem_span_singleton.mpr
            (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left b.natAbs c.natAbs)))))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mem_span_singleton.mpr
            (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right b.natAbs c.natAbs)))))
    have hgcd_dvd : Nat.gcd b.natAbs c.natAbs ∣ x.natAbs :=
      Int.ofNat_dvd_left.mp (Ideal.mem_span_singleton.mp (hBC_le hxBC))
    have hlcm_dvd : Nat.lcm a.natAbs (Nat.gcd b.natAbs c.natAbs) ∣ x.natAbs :=
      Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr hxA) hgcd_dvd
    have hlcm_int_dvd :
        ((Nat.gcd (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs) : ℕ) : ℤ) ∣ x :=
      Int.ofNat_dvd_left.mpr ((gcd_lcm_dvd_lcm_gcd a.natAbs b.natAbs c.natAbs).trans hlcm_dvd)
    have hbez :
        ((Nat.gcd (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs) : ℕ) : ℤ) =
          (Nat.lcm a.natAbs b.natAbs : ℤ) *
              Nat.gcdA (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs) +
            (Nat.lcm a.natAbs c.natAbs : ℤ) *
              Nat.gcdB (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs) :=
      Nat.gcd_eq_gcd_ab (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs)
    have hab_mem : (Nat.lcm a.natAbs b.natAbs : ℤ) ∈
        Submodule.span ℤ {a} ⊓ Submodule.span ℤ {b} :=
      ⟨Ideal.mem_span_singleton.mpr
          (dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _))),
        Ideal.mem_span_singleton.mpr
          (dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)))⟩
    have hac_mem : (Nat.lcm a.natAbs c.natAbs : ℤ) ∈
        Submodule.span ℤ {a} ⊓ Submodule.span ℤ {c} :=
      ⟨Ideal.mem_span_singleton.mpr
          (dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _))),
        Ideal.mem_span_singleton.mpr
          (dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)))⟩
    have hgcd_sup :
        ((Nat.gcd (Nat.lcm a.natAbs b.natAbs) (Nat.lcm a.natAbs c.natAbs) : ℕ) : ℤ) ∈
          (Submodule.span ℤ {a} ⊓ Submodule.span ℤ {b}) ⊔
            (Submodule.span ℤ {a} ⊓ Submodule.span ℤ {c}) := by
      rw [hbez]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hab_mem))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hac_mem))
    rcases hlcm_int_dvd with ⟨k, rfl⟩
    exact Ideal.mul_mem_right k _ hgcd_sup
  have hsemi : IsSemisimple ℤ := by
    rw [isSemisimple_iff_forall_mem_isMaximal]
    intro x hx
    by_contra hx0
    have hq_prime : Nat.Prime (Nat.factorial x.natAbs + 1).minFac :=
      Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos _)))
    have hq_max : (Ideal.span {((Nat.factorial x.natAbs + 1).minFac : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (int_prime_of_natPrime hq_prime).irreducible
    have hx_mem : x ∈ Ideal.span {((Nat.factorial x.natAbs + 1).minFac : ℤ)} := hx hq_max
    rw [Ideal.mem_span_singleton] at hx_mem
    have hq_dvd_x : (Nat.factorial x.natAbs + 1).minFac ∣ x.natAbs :=
      Int.natCast_dvd.mp hx_mem
    have hq_dvd_fac : (Nat.factorial x.natAbs + 1).minFac ∣ Nat.factorial x.natAbs :=
      hq_dvd_x.trans (Nat.dvd_factorial (Int.natAbs_pos.mpr hx0) le_rfl)
    have hq_dvd_succ : (Nat.factorial x.natAbs + 1).minFac ∣ Nat.factorial x.natAbs + 1 :=
      Nat.minFac_dvd (Nat.factorial x.natAbs + 1)
    exact hq_prime.not_dvd_one ((Nat.dvd_add_right hq_dvd_fac).mp hq_dvd_succ)
  have h2max : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (int_prime_of_natPrime Nat.prime_two).irreducible
  have h2zmax : (Ideal.span {(2 : ℤ)}).IsZMaximal :=
    isZMaximal_iff_isMaximal'.mpr h2max
  have h2zp : (Ideal.span {(2 : ℤ)}).IsZPrime :=
    isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨h2max.isPrime, h2max.isZIdeal⟩
  have h2zsi : IsZStronglyIrreducible (Ideal.span {(2 : ℤ)}) :=
    isZPrime_isZStronglyIrreducible h2zp
  have hbot_zp : (⊥ : Ideal ℤ).IsZPrime :=
    isZPrime_iff_isPrime_and_isZIdeal.mpr
      ⟨Ideal.isPrime_bot, bot_isZIdeal_of_isSemisimple hsemi⟩
  exact ⟨hznoeth, harith, hsemi, int_not_isBZISemiring, h2zmax, h2zp, h2zsi, hbot_zp,
    Int.not_isZIdeal_span_four⟩

end Papers.arxiv_2410_09052
