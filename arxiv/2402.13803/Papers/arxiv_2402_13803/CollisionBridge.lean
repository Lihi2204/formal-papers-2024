module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.HardSphereFlow
public import Papers.arxiv_2402_13803.CollisionMap

/-!
# Equivalence Bridge Between Hard-Sphere Flow and Reduced Collision Map

Formalizes the exact equivalence between the three-body hard-sphere flow (`ThreeBodyState`,
`freeFlow`, `binaryCollision`, `IsHardSphereFlowOn`) and the reduced discrete dynamical system
(`CollisionState`, `collisionTime`, `collisionMap`) from Section 2.2 of Théophile Dolmaire and
Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$*
(`arXiv:2402.13803`), together with a non-degenerate 2D benchmark witness.

## Main declarations

- `Papers.arxiv_2402_13803.CollisionState.ofState`, `CollisionState.toState`,
  `CollisionState.ofState_toState`, `CollisionState.toState_ofState`,
  `CollisionState.isAdmissible_ofState`,
  `CollisionState.isAdmissible_ofState_of_otherPairsInterior`.
- `Papers.arxiv_2402_13803.ofState_perm_swap_binaryCollision`,
  `collisionMap_eq_swap_ofState_binaryCollision`, `toState_freeFlow_preCollision`,
  `freeFlow_toState_mem_phaseInterior`.
- `Papers.arxiv_2402_13803.flowStep_dt_eq_collisionTime`, `flowStep_eq_collisionMap`,
  `flowStep_eq_collisionMap_swap`, `flowStep_eq_collisionMap_swap_of_p02`.
- `Papers.arxiv_2402_13803.witnessState2D`, `witness_2d_collisionMap_agreement`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2
(`\label{EQUATSS2.2IterationSystm1}` and preceding reduction from the hard-sphere flow).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

section ModelBridge

variable {d : ℕ}

namespace CollisionState

/-- Extracts the reduced `CollisionState d` centered at particle `0` from a `ThreeBodyState d`. -/
noncomputable def ofState (z : ThreeBodyState d) : CollisionState d where
  ω₁ := contactDir z.pos 0 1
  vel₁ := z.vel 1 - z.vel 0
  sep := ‖z.pos 2 - z.pos 0‖ - 1
  ω₂ := contactDir z.pos 0 2
  vel₂ := z.vel 2 - z.vel 0

theorem ofState_def (z : ThreeBodyState d) :
    ofState z =
      ⟨contactDir z.pos 0 1, z.vel 1 - z.vel 0, ‖z.pos 2 - z.pos 0‖ - 1,
        contactDir z.pos 0 2, z.vel 2 - z.vel 0⟩ := rfl

@[simp, grind =] theorem ofState_ω₁ (z : ThreeBodyState d) :
    (ofState z).ω₁ = contactDir z.pos 0 1 := rfl

@[simp, grind =] theorem ofState_vel₁ (z : ThreeBodyState d) :
    (ofState z).vel₁ = z.vel 1 - z.vel 0 := rfl

@[simp, grind =] theorem ofState_sep (z : ThreeBodyState d) :
    (ofState z).sep = ‖z.pos 2 - z.pos 0‖ - 1 := rfl

@[simp, grind =] theorem ofState_ω₂ (z : ThreeBodyState d) :
    (ofState z).ω₂ = contactDir z.pos 0 2 := rfl

@[simp, grind =] theorem ofState_vel₂ (z : ThreeBodyState d) :
    (ofState z).vel₂ = z.vel 2 - z.vel 0 := rfl

@[simp, grind =] theorem ofState_eta₁ (z : ThreeBodyState d) :
    (ofState z).eta₁ = normalVel z 0 1 := by
  rw [eta₁_def, ofState_vel₁, ofState_ω₁, normalVel_def]

@[simp, grind =] theorem ofState_eta₂ (z : ThreeBodyState d) :
    (ofState z).eta₂ = normalVel z 0 2 := by
  rw [eta₂_def, ofState_vel₂, ofState_ω₂, normalVel_def]

@[simp, grind =] theorem ofState_tang₁ (z : ThreeBodyState d) :
    (ofState z).tang₁ = tangVel z 0 1 := by
  rw [tang₁_def, ofState_vel₁, ofState_eta₁, ofState_ω₁, tangVel_def]

@[simp, grind =] theorem ofState_tang₂ (z : ThreeBodyState d) :
    (ofState z).tang₂ = tangVel z 0 2 := by
  rw [tang₂_def, ofState_vel₂, ofState_eta₂, ofState_ω₂, tangVel_def]

/-- Embeds a reduced `CollisionState d` into `ThreeBodyState d` with particle `0` at the origin
and at rest. -/
def toState (c : CollisionState d) : ThreeBodyState d where
  pos i := match i with
    | 0 => 0
    | 1 => c.ω₁
    | 2 => (1 + c.sep) • c.ω₂
  vel i := match i with
    | 0 => 0
    | 1 => c.vel₁
    | 2 => c.vel₂

theorem toState_def (c : CollisionState d) :
    c.toState =
      ⟨fun i ↦ match i with | 0 => 0 | 1 => c.ω₁ | 2 => (1 + c.sep) • c.ω₂,
        fun i ↦ match i with | 0 => 0 | 1 => c.vel₁ | 2 => c.vel₂⟩ := rfl

@[simp, grind =] theorem toState_pos_zero (c : CollisionState d) : c.toState.pos 0 = 0 := rfl
@[simp, grind =] theorem toState_pos_one (c : CollisionState d) : c.toState.pos 1 = c.ω₁ := rfl
@[simp, grind =] theorem toState_pos_two (c : CollisionState d) :
    c.toState.pos 2 = (1 + c.sep) • c.ω₂ := rfl
@[simp, grind =] theorem toState_vel_zero (c : CollisionState d) : c.toState.vel 0 = 0 := rfl
@[simp, grind =] theorem toState_vel_one (c : CollisionState d) : c.toState.vel 1 = c.vel₁ := rfl
@[simp, grind =] theorem toState_vel_two (c : CollisionState d) : c.toState.vel 2 = c.vel₂ := rfl

/-- Left inverse `ofState (toState c) = c` for admissible reduced states. -/
theorem ofState_toState {c : CollisionState d} (hc : c.IsAdmissible) : ofState c.toState = c := by
  ext
  · rw [ofState_ω₁, contactDir_def, toState_pos_one, toState_pos_zero, sub_zero, hc.1, inv_one,
      one_smul]
  · rw [ofState_vel₁, toState_vel_one, toState_vel_zero, sub_zero]
  · rw [ofState_sep, toState_pos_two, toState_pos_zero, sub_zero, norm_smul, hc.2.1,
      Real.norm_of_nonneg (by linarith [hc.2.2]), mul_one, add_sub_cancel_left]
  · rw [ofState_ω₂, contactDir_def, toState_pos_two, toState_pos_zero, sub_zero, norm_smul,
      hc.2.1, Real.norm_of_nonneg (by linarith [hc.2.2]), mul_one, smul_smul,
      inv_mul_cancel₀ (by linarith [hc.2.2]), one_smul]
  · rw [ofState_vel₂, toState_vel_two, toState_vel_zero, sub_zero]

/-- Right inverse `(ofState z).toState = z` for states with particle `0` centered at rest and
pair `(0, 1)` in contact. -/
theorem toState_ofState {z : ThreeBodyState d} (hz0 : z.pos 0 = 0) (hv0 : z.vel 0 = 0)
    (hc : inContact z .p01) : (ofState z).toState = z := by
  refine ThreeBodyState.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> dsimp
    · simp [hz0]
    · rw [contactDir_eq_sub_of_norm_eq_one (by
        simpa [inContact_def, Pair.snd_p01, Pair.fst_p01] using hc), hz0, sub_zero]
    · rw [contactDir_def, hz0, sub_zero]
      have hsub : 1 + (‖z.pos 2‖ - 1) = ‖z.pos 2‖ := by ring
      rw [hsub, smul_smul]
      by_cases h2 : ‖z.pos 2‖ = 0
      · have hz2 : z.pos 2 = 0 := norm_eq_zero.mp h2
        rw [hz2, smul_zero]
      · rw [mul_inv_cancel₀ h2, one_smul]
  · fin_cases i <;> dsimp <;> simp [hv0]

/-- Admissibility of `ofState z` when `z.pos 1 ≠ z.pos 0` and `1 < ‖z.pos 2 - z.pos 0‖`. -/
theorem isAdmissible_ofState {z : ThreeBodyState d} (h01 : z.pos 1 ≠ z.pos 0)
    (h02 : 1 < ‖z.pos 2 - z.pos 0‖) : (ofState z).IsAdmissible := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofState_ω₁]; exact norm_contactDir_of_ne h01
  · rw [ofState_ω₂]; exact norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  · rw [ofState_sep]; linarith

/-- Admissibility of `ofState z` from `inContact z .p01` and `otherPairsInterior z .p01`. -/
theorem isAdmissible_ofState_of_otherPairsInterior {z : ThreeBodyState d}
    (hc : inContact z .p01) (ho : otherPairsInterior z .p01) : (ofState z).IsAdmissible := by
  have h01 : z.pos 1 ≠ z.pos 0 := by
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01] at hc
    exact sub_ne_zero.mp (norm_pos_iff.mp (by rw [hc]; exact one_pos))
  have h02 : 1 < ‖z.pos 2 - z.pos 0‖ := (otherPairsInterior_def z .p01).mp ho .p02 (by decide)
  exact isAdmissible_ofState h01 h02

end CollisionState

private lemma ofState_binaryCollision_freeFlow_aux (r : ℝ) {z : ThreeBodyState d}
    (hz01 : inContact z .p01) (hz02 : 1 < ‖z.pos 2 - z.pos 0‖)
    (hη₂ : (CollisionState.ofState z).eta₂ < 0) (hζ : (CollisionState.ofState z).zkParam < 1) :
    let c := CollisionState.ofState z
    let zPre := freeFlow (collisionTime c) z
    CollisionState.ofState ((binaryCollision r 0 2 zPre).perm (Equiv.swap 1 2)) =
      (collisionMap r c).swap := by
  intro c zPre
  have h01 : z.pos 1 ≠ z.pos 0 := by
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01] at hz01
    exact sub_ne_zero.mp (norm_pos_iff.mp (by rw [hz01]; exact one_pos))
  have hadm : c.IsAdmissible := CollisionState.isAdmissible_ofState h01 hz02
  have hpos2 : z.pos 2 - z.pos 0 = (1 + c.sep) • c.ω₂ := by
    rw [CollisionState.ofState_sep, CollisionState.ofState_ω₂, contactDir_def, smul_smul]
    have hne : ‖z.pos 2 - z.pos 0‖ ≠ 0 := by linarith
    have h1 : 1 + (‖z.pos 2 - z.pos 0‖ - 1) = ‖z.pos 2 - z.pos 0‖ := by ring
    rw [h1, mul_inv_cancel₀ hne, one_smul]
  have hpos1 : z.pos 1 - z.pos 0 = c.ω₁ := by
    rw [CollisionState.ofState_ω₁]
    exact (contactDir_eq_sub_of_norm_eq_one
      (by simpa [inContact_def, Pair.snd_p01, Pair.fst_p01] using hz01)).symm
  have hpre2 : zPre.pos 2 - zPre.pos 0 = (collisionMap r c).ω₂ := by
    calc zPre.pos 2 - zPre.pos 0
        = (z.pos 2 - z.pos 0) + collisionTime c • (z.vel 2 - z.vel 0) := by
          simp only [zPre, freeFlow_pos]; module
      _ = (collisionMap r c).ω₂ := by rw [hpos2]; rfl
  have hpre1 : zPre.pos 1 - zPre.pos 0 = c.ω₁ + collisionTime c • c.vel₁ := by
    calc zPre.pos 1 - zPre.pos 0
        = (z.pos 1 - z.pos 0) + collisionTime c • (z.vel 1 - z.vel 0) := by
          simp only [zPre, freeFlow_pos]; module
      _ = c.ω₁ + collisionTime c • c.vel₁ := by rw [hpos1]; rfl
  have hnorm2 : ‖zPre.pos 2 - zPre.pos 0‖ = 1 := by
    let c' : CollisionState d := ⟨c.ω₁, c.ω₁, c.sep, c.ω₂, c.vel₂⟩
    have hc'η₁ : 0 < c'.eta₁ := by
      rw [CollisionState.eta₁_def, real_inner_self_eq_norm_sq, hadm.1, one_pow]
      exact one_pos
    have hτ : collisionTime c' = collisionTime c := rfl
    have h0 := norm_free_sep_at_collisionTime (c := c') ⟨hadm, hc'η₁, hη₂, hζ⟩
    simpa [c', hτ, hpre2, collisionMap_ω₂] using h0
  have hdir2 : contactDir zPre.pos 0 2 = (collisionMap r c).ω₂ := by
    rw [contactDir_eq_sub_of_norm_eq_one hnorm2, hpre2]
  have hnorm1 : ‖zPre.pos 1 - zPre.pos 0‖ = 1 + nextSep c := by
    rw [hpre1, ← one_add_nextSep_eq_norm hadm.1]
  have hdir1 : contactDir zPre.pos 0 1 = (collisionMap r c).ω₁ := by
    rw [contactDir_def, hnorm1, hpre1, collisionMap_ω₁]
  have hη_pre : normalVel zPre 0 2 =
      ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫ := by
    rw [normalVel_def, freeFlow_vel, hdir2, collisionMap_ω₂, CollisionState.ofState_vel₂]
  have hs0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 = 1 := by decide
  refine CollisionState.ext ?_ ?_ ?_ ?_ ?_
  · rw [CollisionState.ofState_ω₁, contactDir_def, ThreeBodyState.perm_pos,
      ThreeBodyState.perm_pos, hs0, hs1, binaryCollision_pos,
      ← contactDir_def, hdir2, CollisionState.swap_ω₁]
  · rw [CollisionState.ofState_vel₁, ThreeBodyState.perm_vel, ThreeBodyState.perm_vel, hs0, hs1,
      binaryCollision_vel_snd r (by decide) zPre, binaryCollision_vel_fst r 0 2 zPre, hdir2,
      hη_pre]
    dsimp only [zPre]
    rw [freeFlow_vel, CollisionState.swap_vel₁, collisionMap_vel₂]
    have hv2 : z.vel 2 - z.vel 0 = c.vel₂ := rfl
    calc z.vel 2 - ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
          (collisionMap r c).ω₂ -
        (z.vel 0 + ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
          (collisionMap r c).ω₂)
        = (z.vel 2 - z.vel 0) -
            ((1 + r) * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
              (collisionMap r c).ω₂ := by module
      _ = c.vel₂ - ((1 + r) * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
            ((1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂) := by rw [hv2, collisionMap_ω₂]
  · rw [CollisionState.ofState_sep, ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs2,
      binaryCollision_pos, hnorm1, CollisionState.swap_sep, collisionMap_sep]
    ring
  · rw [CollisionState.ofState_ω₂, contactDir_def, ThreeBodyState.perm_pos,
      ThreeBodyState.perm_pos, hs0, hs2, binaryCollision_pos,
      ← contactDir_def, hdir1, CollisionState.swap_ω₂]
  · rw [CollisionState.ofState_vel₂, ThreeBodyState.perm_vel, ThreeBodyState.perm_vel, hs0, hs2,
      binaryCollision_vel_of_ne r (by decide) (by decide) zPre,
      binaryCollision_vel_fst r 0 2 zPre, hdir2, hη_pre]
    dsimp only [zPre]
    rw [freeFlow_vel, CollisionState.swap_vel₂, collisionMap_vel₁]
    have hv1 : z.vel 1 - z.vel 0 = c.vel₁ := rfl
    calc z.vel 1 -
        (z.vel 0 + ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
          (collisionMap r c).ω₂)
        = (z.vel 1 - z.vel 0) -
            ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
              (collisionMap r c).ω₂ := by module
      _ = c.vel₁ - ((1 + r) / 2 * ⟪c.vel₂, (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂⟫) •
            ((1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂) := by rw [hv1, collisionMap_ω₂]

/-- Exact equivalence between `ofState ((binaryCollision r 0 2 (freeFlow (collisionTime c) z)).perm
(Equiv.swap 1 2))` and `(collisionMap r (ofState z)).swap`. -/
theorem ofState_perm_swap_binaryCollision (r : ℝ) {z : ThreeBodyState d}
    (hc01 : inContact z .p01) (hnext : (CollisionState.ofState z).IsNextCollision02) :
    CollisionState.ofState
        ((binaryCollision r 0 2
          (freeFlow (collisionTime (CollisionState.ofState z)) z)).perm (Equiv.swap 1 2)) =
      (collisionMap r (CollisionState.ofState z)).swap := by
  have hz02 : 1 < ‖z.pos 2 - z.pos 0‖ := by
    have hsep : 0 < (CollisionState.ofState z).sep := hnext.sep_pos
    rw [CollisionState.ofState_sep] at hsep
    linarith
  exact ofState_binaryCollision_freeFlow_aux r hc01 hz02 hnext.eta₂_neg hnext.zkParam_lt_one

/-- Exact equivalence between `collisionMap r c` and the swapped `ofState` after `freeFlow`
and `binaryCollision r 0 2` on `c.toState`. -/
theorem collisionMap_eq_swap_ofState_binaryCollision (r : ℝ) {c : CollisionState d}
    (hc : c.IsNextCollision02) :
    collisionMap r c =
      (CollisionState.ofState
        ((binaryCollision r 0 2 (freeFlow (collisionTime c) c.toState)).perm
          (Equiv.swap 1 2))).swap := by
  have hc01 : inContact c.toState .p01 := by
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01]; simpa using hc.norm_ω₁
  have hof : CollisionState.ofState c.toState = c := CollisionState.ofState_toState hc.isAdmissible
  have hnext : (CollisionState.ofState c.toState).IsNextCollision02 := by rwa [hof]
  have hres := ofState_perm_swap_binaryCollision r hc01 hnext
  rw [hof] at hres
  rw [hres, CollisionState.swap_swap]

/-- Pre-collisional conditions for `freeFlow (collisionTime c) c.toState` at collision `(0, 2)`,
assuming pair `(1, 2)` is strictly separated at `collisionTime c`. -/
theorem toState_freeFlow_preCollision {c : CollisionState d} (hc : c.IsNextCollision02)
    (h12 : 1 < ‖(1 + c.sep) • c.ω₂ - c.ω₁ + collisionTime c • (c.vel₂ - c.vel₁)‖) :
    inContact (freeFlow (collisionTime c) c.toState) .p02 ∧
      otherPairsInterior (freeFlow (collisionTime c) c.toState) .p02 ∧
      normalVel (freeFlow (collisionTime c) c.toState) 0 2 < 0 := by
  let zPre := freeFlow (collisionTime c) c.toState
  have hpos2 : zPre.pos 2 - zPre.pos 0 = (1 + c.sep) • c.ω₂ + collisionTime c • c.vel₂ := by
    simp [zPre, freeFlow_pos]
  have hpos1 : zPre.pos 1 - zPre.pos 0 = c.ω₁ + collisionTime c • c.vel₁ := by
    simp [zPre, freeFlow_pos]
  have hpos12 : zPre.pos 2 - zPre.pos 1 =
      (1 + c.sep) • c.ω₂ - c.ω₁ + collisionTime c • (c.vel₂ - c.vel₁) := by
    simp only [zPre, freeFlow_pos, CollisionState.toState_pos_two, CollisionState.toState_pos_one,
      CollisionState.toState_vel_two, CollisionState.toState_vel_one]
    module
  have hcontact : inContact zPre .p02 := by
    rw [inContact_def, Pair.snd_p02, Pair.fst_p02, hpos2]
    exact norm_free_sep_at_collisionTime hc
  refine ⟨hcontact, ?_, ?_⟩
  · rw [otherPairsInterior_def]
    intro q hqp
    cases q with
    | p01 =>
      rw [Pair.snd_p01, Pair.fst_p01, hpos1]
      exact lt_norm_free_contact_of_pos hc.norm_ω₁ hc.eta₁_pos (collisionTime_pos hc)
    | p02 => exact absurd rfl hqp
    | p12 =>
      rw [Pair.snd_p12, Pair.fst_p12, hpos12]
      exact h12
  · have hnorm : ‖zPre.pos 2 - zPre.pos 0‖ = 1 := by
      simpa [inContact_def, Pair.snd_p02, Pair.fst_p02] using hcontact
    rw [normalVel_eq_inner_of_norm_eq_one hnorm, freeFlow_vel, CollisionState.toState_vel_two,
      CollisionState.toState_vel_zero, sub_zero, hpos2]
    exact inner_vel₂_nextDir_neg hc

/-- Interior separation on `(0, collisionTime c)` for `freeFlow s c.toState` when pair `(1, 2)`
remains strictly separated. -/
theorem freeFlow_toState_mem_phaseInterior {c : CollisionState d} (hc : c.IsNextCollision02)
    (h12 : ∀ s ∈ Set.Ioo (0 : ℝ) (collisionTime c),
      1 < ‖(1 + c.sep) • c.ω₂ - c.ω₁ + s • (c.vel₂ - c.vel₁)‖)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (collisionTime c)) :
    freeFlow s c.toState ∈ phaseInterior d := by
  rw [mem_phaseInterior_iff_pair]
  intro q
  cases q with
  | p01 =>
    simp only [Pair.snd_p01, Pair.fst_p01, freeFlow_pos, CollisionState.toState_pos_one,
      CollisionState.toState_pos_zero, CollisionState.toState_vel_one,
      CollisionState.toState_vel_zero]
    have heq : (c.ω₁ + s • c.vel₁) - (0 + s • (0 : EuclideanSpace ℝ (Fin d))) =
        c.ω₁ + s • c.vel₁ := by module
    rw [heq]
    exact lt_norm_free_contact_of_pos hc.norm_ω₁ hc.eta₁_pos hs.1
  | p02 =>
    simp only [Pair.snd_p02, Pair.fst_p02, freeFlow_pos, CollisionState.toState_pos_two,
      CollisionState.toState_pos_zero, CollisionState.toState_vel_two,
      CollisionState.toState_vel_zero]
    have heq : ((1 + c.sep) • c.ω₂ + s • c.vel₂) - (0 + s • (0 : EuclideanSpace ℝ (Fin d))) =
        (1 + c.sep) • c.ω₂ + s • c.vel₂ := by module
    rw [heq]
    exact lt_norm_free_sep_of_mem_Ico hc ⟨hs.1.le, hs.2⟩
  | p12 =>
    simp only [Pair.snd_p12, Pair.fst_p12, freeFlow_pos, CollisionState.toState_pos_two,
      CollisionState.toState_pos_one, CollisionState.toState_vel_two,
      CollisionState.toState_vel_one]
    have heq : ((1 + c.sep) • c.ω₂ + s • c.vel₂) - (c.ω₁ + s • c.vel₁) =
        (1 + c.sep) • c.ω₂ - c.ω₁ + s • (c.vel₂ - c.vel₁) := by module
    rw [heq]
    exact h12 s hs

/-- Exact step-time identification `t (n + 1) - t n = collisionTime (ofState (z (t n)))` along an
`IsHardSphereFlowOn` transition from pair `(0, 1)` to pair `(0, 2)`. -/
theorem flowStep_dt_eq_collisionTime {r T : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsHardSphereFlowOn r z T t p) {n : ℕ}
    (hp0 : p n = .p01) (hp1 : p (n + 1) = .p02) :
    let c := CollisionState.ofState (z (t n))
    t (n + 1) - t n = collisionTime c ∧ c.eta₂ < 0 ∧ c.zkParam < 1 := by
  intro c
  let z₀ := z (t n)
  let τ := t (n + 1) - t n
  let zPre := preCollisionState z t n
  have hpre_def : zPre = freeFlow τ z₀ := preCollisionState_def z t n
  have hτ_pos : 0 < τ := sub_pos.mpr (h.2.2.1 (Nat.lt_succ_self n))
  have ho01 : otherPairsInterior z₀ .p01 := hp0 ▸ h.otherPairsInterior_at n
  have hz02 : 1 < ‖z₀.pos 2 - z₀.pos 0‖ := (otherPairsInterior_def z₀ .p01).mp ho01 .p02 (by decide)
  have hc_sep : 0 < c.sep := by rw [CollisionState.ofState_sep]; linarith
  have hω₁ : ‖c.ω₁‖ = 1 := by
    have hc01 : inContact z₀ .p01 := hp0 ▸ h.inContact_at n
    rw [inContact_def, Pair.snd_p01, Pair.fst_p01] at hc01
    rw [CollisionState.ofState_ω₁]
    exact norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by rw [hc01]; exact one_pos)))
  have hω₂ : ‖c.ω₂‖ = 1 := by
    rw [CollisionState.ofState_ω₂]
    exact norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  have hpos2 : z₀.pos 2 - z₀.pos 0 = (1 + c.sep) • c.ω₂ := by
    rw [CollisionState.ofState_sep, CollisionState.ofState_ω₂, contactDir_def, smul_smul]
    have hne : ‖z₀.pos 2 - z₀.pos 0‖ ≠ 0 := by linarith
    have h1 : 1 + (‖z₀.pos 2 - z₀.pos 0‖ - 1) = ‖z₀.pos 2 - z₀.pos 0‖ := by ring
    rw [h1, mul_inv_cancel₀ hne, one_smul]
  have hstep := h.2.2.2.2.2.2.2.2.2 n
  have hc02 : inContact zPre .p02 := hp1 ▸ hstep.1
  have hη02 : normalVel zPre 0 2 < 0 := by simpa [hp1] using hstep.2.2.1
  have hpre2 : zPre.pos 2 - zPre.pos 0 = (1 + c.sep) • c.ω₂ + τ • c.vel₂ := by
    calc zPre.pos 2 - zPre.pos 0
        = (z₀.pos 2 - z₀.pos 0) + τ • (z₀.vel 2 - z₀.vel 0) := by
          simp only [hpre_def, freeFlow_pos]; module
      _ = (1 + c.sep) • c.ω₂ + τ • c.vel₂ := by rw [hpos2]; rfl
  have hnorm_pre : ‖(1 + c.sep) • c.ω₂ + τ • c.vel₂‖ = 1 := by
    rw [← hpre2]; simpa [inContact_def, Pair.snd_p02, Pair.fst_p02] using hc02
  have hquad0 : ‖c.vel₂‖ ^ 2 * τ ^ 2 + 2 * (1 + c.sep) * c.eta₂ * τ + c.sep * (2 + c.sep) = 0 := by
    rw [← norm_sq_free_sep hω₂ τ, hnorm_pre, one_pow, sub_self]
  have hlin_neg : ‖c.vel₂‖ ^ 2 * τ + (1 + c.sep) * c.eta₂ < 0 := by
    have hnorm2 : ‖zPre.pos 2 - zPre.pos 0‖ = 1 := by
      simpa [inContact_def, Pair.snd_p02, Pair.fst_p02] using hc02
    have h0 : normalVel zPre 0 2 = ⟪zPre.vel 2 - zPre.vel 0, zPre.pos 2 - zPre.pos 0⟫ :=
      normalVel_eq_inner_of_norm_eq_one hnorm2
    rw [h0] at hη02
    simp only [hpre_def, freeFlow_vel] at hη02
    have hpos_pre : (freeFlow τ z₀).pos 2 - (freeFlow τ z₀).pos 0 =
        (1 + c.sep) • c.ω₂ + τ • c.vel₂ := hpre_def ▸ hpre2
    rw [hpos_pre, inner_add_right, inner_smul_right, inner_smul_right] at hη02
    have hvel2_eq : z₀.vel 2 - z₀.vel 0 = c.vel₂ := rfl
    rw [hvel2_eq, real_inner_self_eq_norm_sq, ← CollisionState.eta₂_def] at hη02
    linarith
  have hη₂_neg : c.eta₂ < 0 := by
    have hnonneg : 0 ≤ ‖c.vel₂‖ ^ 2 * τ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hpos : 0 < c.sep * (2 + c.sep) := mul_pos hc_sep (by linarith)
    have hpos_coeff : 0 < 2 * (1 + c.sep) * τ := mul_pos (mul_pos two_pos (by linarith)) hτ_pos
    have hmul : (2 * (1 + c.sep) * τ) * c.eta₂ < 0 := by linarith
    exact ((mul_neg_iff.mp hmul).resolve_right (fun hp ↦ lt_asymm hpos_coeff hp.1)).2
  have hvel2_pos : 0 < ‖c.vel₂‖ ^ 2 := by
    rw [CollisionState.norm_sq_vel₂ hω₂]
    linarith [sq_pos_of_neg hη₂_neg, sq_nonneg ‖c.tang₂‖]
  have hid : (‖c.vel₂‖ ^ 2 * τ + (1 + c.sep) * c.eta₂) ^ 2 =
      (1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2 := by
    linear_combination ‖c.vel₂‖ ^ 2 * hquad0
  have hdisc_pos : 0 < (1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2 := by
    rw [← hid]; exact sq_pos_of_neg hlin_neg
  have hζ : c.zkParam < 1 := by
    rw [CollisionState.zkParam_def,
      div_lt_one (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_neg hη₂_neg))]
    linarith
  have hroot : ‖c.vel₂‖ ^ 2 * τ + (1 + c.sep) * c.eta₂ =
      -Real.sqrt ((1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2) := by
    have hsq := Real.sqrt_sq_eq_abs (‖c.vel₂‖ ^ 2 * τ + (1 + c.sep) * c.eta₂)
    rw [abs_of_neg hlin_neg, hid] at hsq
    linarith
  have hτ_eq : τ = ((1 + c.sep) * (-c.eta₂) -
      Real.sqrt ((1 + c.sep) ^ 2 * c.eta₂ ^ 2 - c.sep * (2 + c.sep) * ‖c.vel₂‖ ^ 2)) /
      ‖c.vel₂‖ ^ 2 := by
    rw [eq_div_iff hvel2_pos.ne']; linarith
  let c' : CollisionState d := ⟨c.ω₁, c.ω₁, c.sep, c.ω₂, c.vel₂⟩
  have hc'η₁ : 0 < c'.eta₁ := by
    rw [CollisionState.eta₁_def, real_inner_self_eq_norm_sq, hω₁, one_pow]; exact one_pos
  exact ⟨hτ_eq.trans (collisionTime_eq_sub_sqrt (c := c')
    ⟨⟨hω₁, hω₂, hc_sep⟩, hc'η₁, hη₂_neg, hζ⟩).symm, hη₂_neg, hζ⟩

/-- Exact step correspondence `(ofState ((z (t (n + 1))).perm (Equiv.swap 1 2))).swap =
collisionMap r (ofState (z (t n)))` along an `IsHardSphereFlowOn` transition `(0, 1) → (0, 2)`. -/
theorem flowStep_eq_collisionMap {r T : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsHardSphereFlowOn r z T t p) {n : ℕ}
    (hp0 : p n = .p01) (hp1 : p (n + 1) = .p02) :
    (CollisionState.ofState ((z (t (n + 1))).perm (Equiv.swap 1 2))).swap =
      collisionMap r (CollisionState.ofState (z (t n))) := by
  have hdt := flowStep_dt_eq_collisionTime h hp0 hp1
  have hc01 : inContact (z (t n)) .p01 := hp0 ▸ h.inContact_at n
  have ho01 : otherPairsInterior (z (t n)) .p01 := hp0 ▸ h.otherPairsInterior_at n
  have hz02 : 1 < ‖(z (t n)).pos 2 - (z (t n)).pos 0‖ :=
    (otherPairsInterior_def (z (t n)) .p01).mp ho01 .p02 (by decide)
  have hstep := h.2.2.2.2.2.2.2.2.2 n
  have hzn1 : z (t (n + 1)) = binaryCollision r 0 2 (preCollisionState z t n) := by
    simpa [hp1] using hstep.2.2.2
  have hpre_eq : preCollisionState z t n =
      freeFlow (collisionTime (CollisionState.ofState (z (t n)))) (z (t n)) := by
    rw [preCollisionState_def, hdt.1]
  rw [hzn1, hpre_eq, ofState_binaryCollision_freeFlow_aux r hc01 hz02 hdt.2.1 hdt.2.2,
    CollisionState.swap_swap]

/-- Exact colliding/spectator step correspondence `ofState ((z (t (n + 1))).perm
(Equiv.swap 1 2)) = (collisionMap r (ofState (z (t n)))).swap` along `(0, 1) → (0, 2)`. -/
theorem flowStep_eq_collisionMap_swap {r T : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsHardSphereFlowOn r z T t p) {n : ℕ}
    (hp0 : p n = .p01) (hp1 : p (n + 1) = .p02) :
    CollisionState.ofState ((z (t (n + 1))).perm (Equiv.swap 1 2)) =
      (collisionMap r (CollisionState.ofState (z (t n)))).swap := by
  rw [← flowStep_eq_collisionMap h hp0 hp1, CollisionState.swap_swap]

/-- Exact colliding/spectator step correspondence along the swapped transition
`(0, 2) → (0, 1)` of `IsHardSphereFlowOn`. -/
theorem flowStep_eq_collisionMap_swap_of_p02 {r T : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsHardSphereFlowOn r z T t p) {n : ℕ}
    (hp0 : p n = .p02) (hp1 : p (n + 1) = .p01) :
    CollisionState.ofState (z (t (n + 1))) =
      (collisionMap r (CollisionState.ofState ((z (t n)).perm (Equiv.swap 1 2)))).swap := by
  have hperm := h.perm (Equiv.swap 1 2)
  have hp0' : (p n).mapPerm (Equiv.swap 1 2) = .p01 := by rw [hp0]; rfl
  have hp1' : (p (n + 1)).mapPerm (Equiv.swap 1 2) = .p02 := by rw [hp1]; rfl
  have hstep := flowStep_eq_collisionMap_swap hperm hp0' hp1'
  simpa [← ThreeBodyState.perm_mul] using hstep

private lemma norm_e2_0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

private lemma norm_e2_1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

private lemma inner_e2_01 :
    ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = 0 := by
  simp [PiLp.inner_apply]

private lemma inner_e2_10 :
    ⟪(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 0 := by
  rw [real_inner_comm]; exact inner_e2_01

private lemma norm_sq_comb_e2 (a b : ℝ) :
    ‖a • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      b • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_e2_0, norm_e2_1, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, inner_e2_01]
  ring

/-- Non-degenerate 2D benchmark state with orthogonal contact vectors `ω₁ = (1, 0)`,
`ω₂ = (0, 1)`, separation `d = 1`, `W₁ = (1, 1)`, and `W₂ = (1, -2)` (hence nonzero tangential
components, `\zeta = 15/16`, and `\tau = 3/5`). -/
noncomputable def witnessState2D : CollisionState 2 where
  ω₁ := EuclideanSpace.single 0 1
  vel₁ := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  sep := 1
  ω₂ := EuclideanSpace.single 1 1
  vel₂ := EuclideanSpace.single 0 1 - (2 : ℝ) • EuclideanSpace.single 1 1

/-- Verification that `witnessState2D` is genuinely non-degenerate (`ω₁ ⊥ ω₂`, `tang₁ ≠ 0`,
`tang₂ ≠ 0`), satisfies `IsNextCollision02`, keeps pair `(1, 2)` strictly separated on `[0, τ]`,
and makes `collisionMap r witnessState2D` agree exactly with `binaryCollision r 0 2` after
`freeFlow (collisionTime witnessState2D)`. -/
theorem witness_2d_collisionMap_agreement (r : ℝ) :
    witnessState2D.IsNextCollision02 ∧
    ⟪witnessState2D.ω₁, witnessState2D.ω₂⟫ = 0 ∧
    witnessState2D.tang₁ ≠ 0 ∧
    witnessState2D.tang₂ ≠ 0 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (collisionTime witnessState2D),
      1 < ‖(1 + witnessState2D.sep) • witnessState2D.ω₂ - witnessState2D.ω₁ +
        t • (witnessState2D.vel₂ - witnessState2D.vel₁)‖) ∧
    collisionMap r witnessState2D =
      (CollisionState.ofState
        ((binaryCollision r 0 2
          (freeFlow (collisionTime witnessState2D) witnessState2D.toState)).perm
          (Equiv.swap 1 2))).swap := by
  let c := witnessState2D
  have hη₁ : c.eta₁ = 1 := by
    rw [CollisionState.eta₁_def]
    change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1,
      EuclideanSpace.single 0 1⟫ = 1
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_e2_0, inner_e2_10]; ring
  have hη₂ : c.eta₂ = -2 := by
    rw [CollisionState.eta₂_def]
    change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (2 : ℝ) • EuclideanSpace.single 1 1,
      EuclideanSpace.single 1 1⟫ = -2
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, inner_e2_01,
      real_inner_self_eq_norm_sq, norm_e2_1]; ring
  have hv₂_sq : ‖c.vel₂‖ ^ 2 = 5 := by
    have hvel : c.vel₂ = (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (2 : ℝ) • EuclideanSpace.single 1 1 = _
      module
    rw [hvel, norm_sq_comb_e2]; norm_num
  have hζ : c.zkParam = 15 / 16 := by
    rw [CollisionState.zkParam_def, hv₂_sq, hη₂]; norm_num [c, witnessState2D]
  have hnext : c.IsNextCollision02 :=
    ⟨⟨norm_e2_0, norm_e2_1, by norm_num [c, witnessState2D]⟩,
      by linarith, by linarith, by linarith⟩
  have hτ : collisionTime c = 3 / 5 := by
    rw [collisionTime_def, hv₂_sq, hη₂, hζ, show (1 : ℝ) - 15 / 16 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num [c, witnessState2D]
  have htang₁ : c.tang₁ ≠ 0 := by
    intro h0
    have ht : c.tang₁ = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [CollisionState.tang₁_def, hη₁]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1) -
        (1 : ℝ) • EuclideanSpace.single 0 1 = _
      module
    have hn := norm_e2_1; rw [← ht, h0, norm_zero] at hn; exact zero_ne_one hn
  have htang₂ : c.tang₂ ≠ 0 := by
    intro h0
    have ht : c.tang₂ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [CollisionState.tang₂_def, hη₂]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (2 : ℝ) • EuclideanSpace.single 1 1) -
        (-2 : ℝ) • EuclideanSpace.single 1 1 = _
      module
    have hn := norm_e2_0; rw [← ht, h0, norm_zero] at hn; exact zero_ne_one hn
  have hsep12 : ∀ t ∈ Set.Icc (0 : ℝ) (collisionTime c),
      1 < ‖(1 + c.sep) • c.ω₂ - c.ω₁ + t • (c.vel₂ - c.vel₁)‖ := by
    intro t ht
    have ht_le : t ≤ 3 / 5 := hτ ▸ ht.2
    have hvec : (1 + c.sep) • c.ω₂ - c.ω₁ + t • (c.vel₂ - c.vel₁) =
        (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (2 - 3 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [c, witnessState2D]; ring
    have hsq : ‖(1 + c.sep) • c.ω₂ - c.ω₁ + t • (c.vel₂ - c.vel₁)‖ ^ 2 =
        1 + (2 - 3 * t) ^ 2 := by rw [hvec, norm_sq_comb_e2]; ring
    nlinarith [norm_nonneg ((1 + c.sep) • c.ω₂ - c.ω₁ + t • (c.vel₂ - c.vel₁))]
  exact ⟨hnext, inner_e2_01, htang₁, htang₂, hsep12,
    collisionMap_eq_swap_ofState_binaryCollision r hnext⟩

end ModelBridge

end Papers.arxiv_2402_13803
