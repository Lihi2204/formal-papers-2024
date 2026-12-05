module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleDuality
public import PaperLib.Topology.BorsukUlam.AntipodalSphere
public import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Two-Hemisphere Simplicial Mod-2 Parity and Prism Step Invariance

Develops the two-hemisphere Kuhn-simplex mod-2 parity functional (`twoHemiParitySum`) and its
invariance across small homotopy steps (`twoHemiParitySum_eq_of_norm_sub_lt`) supporting
Proposition 10 of Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov, and Thomas
(*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`).

## Main declarations

* `Papers.arxiv_2406_12537.twoHemiParitySum`
* `Papers.arxiv_2406_12537.twoHemiParitySum_id`
* `Papers.arxiv_2406_12537.twoHemiParitySum_eq_zero_of_even`
* `Papers.arxiv_2406_12537.twoHemiParitySum_eq_of_norm_sub_lt`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 472–480):
  - Simplicial mod-2 parity invariant supporting Proposition 10.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_12537

/-! ### Two-hemisphere mod-2 parity sum and prism step invariance -/

section TwoHemiParity

/-- Antipodal involution on `AntipodalSphere (m + 1)`. -/
noncomputable def antipodePt {m : ℕ} (s : AntipodalSphere (m + 1)) :
    AntipodalSphere (m + 1) :=
  Multiplicative.ofAdd (1 : ZMod 2) • s

lemma antipodePt_val {m : ℕ} (s : AntipodalSphere (m + 1)) :
    (antipodePt s).1 = -s.1 := by
  simp [antipodePt]

lemma antipodePt_involutive {m : ℕ} (s : AntipodalSphere (m + 1)) :
    antipodePt (antipodePt s) = s := by
  dsimp only [antipodePt]
  rw [smul_smul, ← ofAdd_add]
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h0, ofAdd_zero, one_smul]

/-- Total $\mathbb{Z}/2\mathbb{Z}$ alternating-simplex parity sum over upper and lower cubical
hemispheres of $S^m$. -/
noncomputable def twoHemiParitySum {m : ℕ}
    (G : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)) {N : ℕ} (hN : 1 ≤ N) : ZMod 2 :=
  ∑ b ∈ AntipodalSphere.cubeGrid m N, ∑ π : Equiv.Perm (Fin m),
    (AntipodalSphere.labelAltZMod2 true
      (AntipodalSphere.gridLabel (Nat.succ_pos m) G hN ∘ AntipodalSphere.kuhnVertex b π) +
     AntipodalSphere.labelAltZMod2 true
      (AntipodalSphere.gridLabel (Nat.succ_pos m) (G ∘ antipodePt) hN ∘
        AntipodalSphere.kuhnVertex b π))

/-- For the identity map on $S^m$, `twoHemiParitySum id hN` equals `1 : ZMod 2` whenever adjacent
grid points avoid complementary labels. -/
lemma twoHemiParitySum_id {m : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hcomp : ∀ x₁ x₂ : Fin m → ℤ,
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c, |x₁ c - x₂ c| ≤ 1) →
      (AntipodalSphere.gridLabel (Nat.succ_pos m) id hN x₁).1 =
        (AntipodalSphere.gridLabel (Nat.succ_pos m) id hN x₂).1 →
      (AntipodalSphere.gridLabel (Nat.succ_pos m) id hN x₁).2 =
        (AntipodalSphere.gridLabel (Nat.succ_pos m) id hN x₂).2) :
    twoHemiParitySum (m := m) id hN = 1 := by
  have hlow : ∀ (b : Fin m → ℤ) (π : Equiv.Perm (Fin m)),
      AntipodalSphere.labelAltZMod2 true
        (AntipodalSphere.gridLabel (Nat.succ_pos m) (id ∘ antipodePt) hN ∘
          AntipodalSphere.kuhnVertex b π) =
      AntipodalSphere.labelAltZMod2 false
        (AntipodalSphere.gridLabel (Nat.succ_pos m) id hN ∘ AntipodalSphere.kuhnVertex b π) := by
    intro b π
    have hpt : (AntipodalSphere.gridLabel (Nat.succ_pos m) (id ∘ antipodePt) hN ∘
        AntipodalSphere.kuhnVertex b π) =
        fun i ↦ ((AntipodalSphere.gridLabel (Nat.succ_pos m) id hN
          (AntipodalSphere.kuhnVertex b π i)).1,
          !(AntipodalSphere.gridLabel (Nat.succ_pos m) id hN
            (AntipodalSphere.kuhnVertex b π i)).2) := by
      ext i : 1
      simp only [Function.comp_apply, id_eq, AntipodalSphere.gridLabel_def, antipodePt,
        AntipodalSphere.sphereLabel_gen_smul]
      rfl
    rw [hpt, AntipodalSphere.labelAltZMod2_not true]
    rfl
  have heq : twoHemiParitySum (m := m) id hN =
      AntipodalSphere.kuhnParitySum (Nat.succ_pos m) id hN := by
    rw [twoHemiParitySum, AntipodalSphere.kuhnParitySum_def]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hlow b π]
  rw [heq]
  exact AntipodalSphere.kuhnParitySum_eq_one (Nat.succ_pos m) hN m id (fun _ ↦ rfl) hcomp

/-- For any even map $G : S^m \to S^m$ ($G(-s) = G(s)$), `twoHemiParitySum G hN = 0`. -/
lemma twoHemiParitySum_eq_zero_of_even {m : ℕ}
    {G : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)}
    (heven : ∀ s : AntipodalSphere (m + 1), G (antipodePt s) = G s)
    {N : ℕ} (hN : 1 ≤ N) :
    twoHemiParitySum G hN = 0 := by
  have hcomp : G ∘ antipodePt = G := funext heven
  rw [twoHemiParitySum, hcomp]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  exact CharTwo.add_self_eq_zero _

private lemma sum_perm_kuhnFacet_label_eq {m : ℕ}
    (L : (Fin (m + 1) → ℤ) → Fin (m + 1) × Bool) (b : Fin (m + 1) → ℤ) :
    (∑ π : Equiv.Perm (Fin (m + 1)), ∑ j : Fin (m + 2),
        AntipodalSphere.labelAltZMod2 true (L ∘ AntipodalSphere.kuhnVertex b π ∘ j.succAbove)) =
      ∑ π : Equiv.Perm (Fin (m + 1)),
        (AntipodalSphere.labelAltZMod2 true (L ∘ AntipodalSphere.kuhnVertex b π ∘ Fin.castSucc) +
         AntipodalSphere.labelAltZMod2 true
           (L ∘ AntipodalSphere.kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘
             Fin.castSucc)) := by
  have hsplit : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ j : Fin (m + 2),
          AntipodalSphere.labelAltZMod2 true (L ∘ AntipodalSphere.kuhnVertex b π ∘ j.succAbove)) =
        AntipodalSphere.labelAltZMod2 true (L ∘ AntipodalSphere.kuhnVertex b π ∘ Fin.succ) +
        ((∑ r : Fin m, AntipodalSphere.labelAltZMod2 true
            (L ∘ AntipodalSphere.kuhnVertex b π ∘ r.castSucc.succ.succAbove)) +
         AntipodalSphere.labelAltZMod2 true
           (L ∘ AntipodalSphere.kuhnVertex b π ∘ Fin.castSucc)) := fun π ↦ by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero, Fin.sum_univ_castSucc, Fin.succ_last,
      Fin.succAbove_last]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hint : (∑ x : Fin m, ∑ y : Equiv.Perm (Fin (m + 1)),
      AntipodalSphere.labelAltZMod2 true
        (L ∘ AntipodalSphere.kuhnVertex b y ∘ x.castSucc.succ.succAbove)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ AntipodalSphere.sum_perm_zmod2_eq_zero_of_swap r _ fun π ↦ by
      rw [AntipodalSphere.kuhnVertex_swap_succAbove]
  rw [hint, zero_add, add_comm]
  congr 1
  let erot : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun π ↦ π.trans (finRotate (m + 1))
      invFun := fun π ↦ π.trans (finRotate (m + 1)).symm
      left_inv := fun π ↦ by ext; simp
      right_inv := fun π ↦ by ext; simp }
  rw [← Fintype.sum_equiv erot _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  dsimp [erot]
  rw [AntipodalSphere.kuhnVertex_finRotate_succ]

private def liftPrismPerm {d : ℕ} (c₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1))) :
    Equiv.Perm (Fin (d + 2)) where
  toFun := Fin.succAboveCases c₀.castSucc (Fin.last (d + 1)) (fun j ↦ (σ j).castSucc)
  invFun := Fin.lastCases c₀.castSucc (fun j ↦ c₀.castSucc.succAbove (σ.symm j))
  left_inv x := by
    refine Fin.succAboveCases c₀.castSucc ?_ (fun j ↦ ?_) x
    · simp
    · simp
  right_inv y := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) y
    · simp
    · simp

@[simp]
private lemma liftPrismPerm_symm_last {d : ℕ} (c₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1))) :
    (liftPrismPerm c₀ σ).symm (Fin.last (d + 1)) = c₀.castSucc := by
  simp [liftPrismPerm]

@[simp]
private lemma liftPrismPerm_succAbove {d : ℕ} (c₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1)))
    (j : Fin (d + 1)) :
    liftPrismPerm c₀ σ (c₀.castSucc.succAbove j) = (σ j).castSucc := by
  simp [liftPrismPerm]

private lemma exists_liftPrismPerm {d : ℕ} (c₀ : Fin (d + 1))
    {π : Equiv.Perm (Fin (d + 2))} (hπ : π.symm (Fin.last (d + 1)) = c₀.castSucc) :
    ∃ σ : Equiv.Perm (Fin (d + 1)), liftPrismPerm c₀ σ = π := by
  have hπ' : π c₀.castSucc = Fin.last (d + 1) := (π.symm_apply_eq.mp hπ).symm
  have hlt : ∀ j : Fin (d + 1), (π (c₀.castSucc.succAbove j)).1 < d + 1 := fun j ↦
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π _).isLt)
      (Fin.val_ne_of_ne fun heq ↦ Fin.succAbove_ne c₀.castSucc j
        (π.injective (heq.trans hπ'.symm)))
  refine ⟨{ toFun := fun j ↦ ⟨(π (c₀.castSucc.succAbove j)).1, hlt j⟩
            invFun := fun k ↦ c₀.predAbove (π.symm k.castSucc)
            left_inv := fun j ↦ by
              ext
              have hcast : (⟨(π (c₀.castSucc.succAbove j)).1, hlt j⟩ : Fin (d + 1)).castSucc =
                  π (c₀.castSucc.succAbove j) := Fin.ext rfl
              change (c₀.predAbove (π.symm
                (⟨(π (c₀.castSucc.succAbove j)).1, hlt j⟩ : Fin (d + 1)).castSucc)).1 = j.1
              rw [hcast, Equiv.symm_apply_apply, Fin.predAbove_succAbove]
            right_inv := fun k ↦ by
              ext
              have hne : π.symm k.castSucc ≠ c₀.castSucc := fun heq ↦ by
                have happ := congrArg π heq
                rw [Equiv.apply_symm_apply, hπ'] at happ
                exact (Fin.castSucc_lt_last k).ne happ
              change (π (c₀.castSucc.succAbove (c₀.predAbove (π.symm k.castSucc)))).1 = k.1
              rw [Fin.succAbove_predAbove hne, Equiv.apply_symm_apply]
              rfl }, ?_⟩
  ext x
  refine Fin.succAboveCases c₀.castSucc ?_ (fun j ↦ ?_) x
  · dsimp only [liftPrismPerm]; simp [hπ']
  · dsimp only [liftPrismPerm]; simp

private lemma liftPrismPerm_injective {d : ℕ} (c₀ : Fin (d + 1)) :
    Function.Injective (liftPrismPerm c₀) := by
  intro σ₁ σ₂ h
  ext j : 1
  have h1 := congrArg (fun τ ↦ τ (c₀.castSucc.succAbove j)) h
  simp only [liftPrismPerm_succAbove, Fin.castSucc_inj] at h1
  exact h1

private lemma sum_perm_succ_split {d : ℕ} (M : Equiv.Perm (Fin (d + 2)) → ZMod 2) :
    (∑ π : Equiv.Perm (Fin (d + 2)), M π) =
      (∑ π' : Equiv.Perm (Fin (d + 1)), M (AntipodalSphere.permCastSucc π')) +
      ∑ c₀ : Fin (d + 1), ∑ σ : Equiv.Perm (Fin (d + 1)), M (liftPrismPerm c₀ σ) := by
  classical
  have hpart : ∀ π : Equiv.Perm (Fin (d + 2)),
      M π = (if π.symm (Fin.last (d + 1)) = Fin.last (d + 1) then M π else 0) +
        ∑ c₀ : Fin (d + 1), if π.symm (Fin.last (d + 1)) = c₀.castSucc then M π else 0 := by
    intro π
    refine Fin.lastCases ?_ (fun c₁ ↦ ?_) (π.symm (Fin.last (d + 1)))
    · have hz : (∑ c₀ : Fin (d + 1), if Fin.last (d + 1) = c₀.castSucc then M π else 0) = 0 :=
        Finset.sum_eq_zero fun c₀ _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (Fin.castSucc_ne_last c₀ h.symm)
      rw [hz, add_zero]
      exact (ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)).symm
    · have hsing : (∑ c₀ : Fin (d + 1), if c₁.castSucc = c₀.castSucc then M π else 0) = M π := by
        rw [Finset.sum_eq_single c₁]
        · exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)
        · intro c₀ _ hne
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Fin.castSucc_inj.mp h.symm))
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ c₁))
      rw [hsing, ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last c₁ h), zero_add]
  rw [Finset.sum_congr rfl fun π _ ↦ hpart π, Finset.sum_add_distrib]
  congr 1
  · have himg : (∑ π' : Equiv.Perm (Fin (d + 1)), M (AntipodalSphere.permCastSucc π')) =
        ∑ π ∈ Finset.univ.image (AntipodalSphere.permCastSucc (m := d + 1)),
          if π.symm (Fin.last (d + 1)) = Fin.last (d + 1) then M π else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ AntipodalSphere.permCastSucc_injective h)]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      exact (ite_eq_left_iff.mpr fun hne ↦
        False.elim (hne (AntipodalSphere.permCastSucc_symm_last π'))).symm
    rw [himg]
    refine (Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ ?_).symm
    refine ite_eq_right_iff.mpr fun hlast ↦ ?_
    obtain ⟨π', rfl⟩ := AntipodalSphere.exists_permCastSucc_of_symm_last hlast
    exact False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ π')))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    have himg : (∑ σ : Equiv.Perm (Fin (d + 1)), M (liftPrismPerm c₀ σ)) =
        ∑ π ∈ Finset.univ.image (liftPrismPerm c₀),
          if π.symm (Fin.last (d + 1)) = c₀.castSucc then M π else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ liftPrismPerm_injective c₀ h)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact (ite_eq_left_iff.mpr fun hne ↦
        False.elim (hne (liftPrismPerm_symm_last c₀ σ))).symm
    rw [himg]
    refine (Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ ?_).symm
    refine ite_eq_right_iff.mpr fun hc₀ ↦ ?_
    obtain ⟨σ, rfl⟩ := exists_liftPrismPerm c₀ hc₀
    exact False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))

private noncomputable def prismTopLabel {m : ℕ}
    (G₁ G₂ : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)) {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (m + 1) → ℤ) : Fin (m + 1) × Bool :=
  AntipodalSphere.sphereLabel (Nat.succ_pos m)
    ((if decide (y (Fin.last m) ≠ 0) then G₂ else G₁)
      (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN (Fin.init y))))

private noncomputable def prismBotLabel {m : ℕ}
    (G₁ G₂ : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)) {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (m + 1) → ℤ) : Fin (m + 1) × Bool :=
  AntipodalSphere.sphereLabel (Nat.succ_pos m)
    ((if decide (y (Fin.last m) ≠ 0) then G₁ else G₂)
      (antipodePt (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN (Fin.init y)))))

private noncomputable def prismPermTerm {m : ℕ}
    (G₁ G₂ : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)) {N : ℕ} (hN : 1 ≤ N)
    (π : Equiv.Perm (Fin (m + 1))) : ZMod 2 :=
  ∑ b' ∈ AntipodalSphere.cubeGrid m N,
    ((AntipodalSphere.labelAltZMod2 true
        (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π ∘ Fin.castSucc) +
      AntipodalSphere.labelAltZMod2 true
        (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0 + Pi.single (π.symm (Fin.last m)) 1) π ∘
            Fin.castSucc)) +
     (AntipodalSphere.labelAltZMod2 true
        (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π ∘ Fin.castSucc) +
      AntipodalSphere.labelAltZMod2 true
        (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0 + Pi.single (π.symm (Fin.last m)) 1) π ∘
            Fin.castSucc)))

/-- Prism cobordism invariance: if adjacent grid values of `G₁` and `G₂` stay within `1 / (m + 1)`
on both hemispheres, then `twoHemiParitySum G₁ hN = twoHemiParitySum G₂ hN`. -/
lemma twoHemiParitySum_eq_of_norm_sub_lt {m : ℕ}
    {G₁ G₂ : AntipodalSphere (m + 1) → AntipodalSphere (m + 1)} {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ x₁ x₂ : Fin m → ℤ,
      (∀ c, -(N : ℤ) ≤ x₁ c ∧ x₁ c ≤ N) → (∀ c, -(N : ℤ) ≤ x₂ c ∧ x₂ c ≤ N) →
      (∀ c, |x₁ c - x₂ c| ≤ 1) →
      ∀ a₁ a₂ : Bool,
        ‖((if a₁ then G₂ else G₁)
            (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN x₁))).1 -
          ((if a₂ then G₂ else G₁)
            (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN x₂))).1‖ <
          1 / ((m + 1 : ℕ) : ℝ) ∧
        ‖((if a₁ then G₂ else G₁)
            (antipodePt (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN x₁)))).1 -
          ((if a₂ then G₂ else G₁)
            (antipodePt (AntipodalSphere.cubeToSphere m (AntipodalSphere.scaleGrid hN x₂)))).1‖ <
          1 / ((m + 1 : ℕ) : ℝ)) :
    twoHemiParitySum G₁ hN = twoHemiParitySum G₂ hN := by
  have hzero_alt : ∀ (b : Bool) (τ : Fin (m + 2) → Fin (m + 1) × Bool),
      AntipodalSphere.labelAltZMod2 b τ = 0 := fun b τ ↦
    AntipodalSphere.labelAltZMod2_eq_zero_of_not_injective b
      (Fintype.not_injective_of_card_lt (f := fun i ↦ (τ i).1) (by simp))
  have hmem_kuhn : ∀ (b' : Fin m → ℤ), b' ∈ AntipodalSphere.cubeGrid m N →
      ∀ (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 2)) (c : Fin m),
        -(N : ℤ) ≤ Fin.init (AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i) c ∧
          Fin.init (AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i) c ≤ N := by
    intro b' hb' π i c
    have hc := (AntipodalSphere.mem_cubeGrid.mp hb') c
    simp only [Fin.init, AntipodalSphere.kuhnVertex_def, Fin.snoc_castSucc]
    split_ifs <;> omega
  have hdiff_kuhn : ∀ (b' : Fin m → ℤ) (π : Equiv.Perm (Fin (m + 1)))
      (i₁ i₂ : Fin (m + 2)) (c : Fin m),
      |Fin.init (AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁) c -
        Fin.init (AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂) c| ≤ 1 := by
    intro b' π i₁ i₂ c
    exact AntipodalSphere.abs_kuhnVertex_sub_le_one
      (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁ i₂ c.castSucc
  have htop_0 : ∀ (b' : Fin m → ℤ), b' ∈ AntipodalSphere.cubeGrid m N →
      (∑ π : Equiv.Perm (Fin (m + 1)),
        (AntipodalSphere.labelAltZMod2 true
            (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π ∘ Fin.castSucc) +
         AntipodalSphere.labelAltZMod2 true
            (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) b' 0 + Pi.single (π.symm (Fin.last m)) 1) π ∘
                Fin.castSucc))) = 0 := by
    intro b' hb'
    rw [← sum_perm_kuhnFacet_label_eq (prismTopLabel G₁ G₂ hN) (Fin.snoc (α := fun _ ↦ ℤ) b' 0)]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hcomp : ∀ i₁ i₂ : Fin (m + 2),
        (prismTopLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁)).1 =
          (prismTopLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂)).1 →
        (prismTopLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁)).2 =
          (prismTopLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂)).2 :=
      fun i₁ i₂ hcoord ↦ AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m)
        ((hstep _ _ (hmem_kuhn b' hb' π i₁) (hmem_kuhn b' hb' π i₂)
          (hdiff_kuhn b' π i₁ i₂)
          (decide (AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁
            (Fin.last m) ≠ 0))
          (decide (AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂
            (Fin.last m) ≠ 0))).1) hcoord
    exact (AntipodalSphere.labelAltZMod2_add_not true hcomp).symm.trans
      (by rw [hzero_alt, hzero_alt, add_zero])
  have hbot_0 : ∀ (b' : Fin m → ℤ), b' ∈ AntipodalSphere.cubeGrid m N →
      (∑ π : Equiv.Perm (Fin (m + 1)),
        (AntipodalSphere.labelAltZMod2 true
            (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π ∘ Fin.castSucc) +
         AntipodalSphere.labelAltZMod2 true
            (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) b' 0 + Pi.single (π.symm (Fin.last m)) 1) π ∘
                Fin.castSucc))) = 0 := by
    intro b' hb'
    rw [← sum_perm_kuhnFacet_label_eq (prismBotLabel G₁ G₂ hN) (Fin.snoc (α := fun _ ↦ ℤ) b' 0)]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hcomp : ∀ i₁ i₂ : Fin (m + 2),
        (prismBotLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁)).1 =
          (prismBotLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂)).1 →
        (prismBotLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁)).2 =
          (prismBotLabel G₁ G₂ hN (AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂)).2 :=
      fun i₁ i₂ hcoord ↦ by
        by_cases hd₁ : AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₁
            (Fin.last m) ≠ 0 <;>
        by_cases hd₂ : AntipodalSphere.kuhnVertex (Fin.snoc (α := fun _ ↦ ℤ) b' 0) π i₂
            (Fin.last m) ≠ 0
        · exact AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m)
            (by simpa [hd₁, hd₂] using (hstep _ _ (hmem_kuhn b' hb' π i₁) (hmem_kuhn b' hb' π i₂)
              (hdiff_kuhn b' π i₁ i₂) false false).2) hcoord
        · exact AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m)
            (by simpa [hd₁, hd₂] using (hstep _ _ (hmem_kuhn b' hb' π i₁) (hmem_kuhn b' hb' π i₂)
              (hdiff_kuhn b' π i₁ i₂) false true).2) hcoord
        · exact AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m)
            (by simpa [hd₁, hd₂] using (hstep _ _ (hmem_kuhn b' hb' π i₁) (hmem_kuhn b' hb' π i₂)
              (hdiff_kuhn b' π i₁ i₂) true false).2) hcoord
        · exact AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt (Nat.succ_pos m)
            (by simpa [hd₁, hd₂] using (hstep _ _ (hmem_kuhn b' hb' π i₁) (hmem_kuhn b' hb' π i₂)
              (hdiff_kuhn b' π i₁ i₂) true true).2) hcoord
    exact (AntipodalSphere.labelAltZMod2_add_not true hcomp).symm.trans
      (by rw [hzero_alt, hzero_alt, add_zero])
  have hsum_all : (∑ π : Equiv.Perm (Fin (m + 1)), prismPermTerm G₁ G₂ hN π) = 0 := by
    simp only [prismPermTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' hb' ↦ ?_
    rw [Finset.sum_add_distrib, htop_0 b' hb', hbot_0 b' hb', add_zero]
  have heq_cast : (∑ π' : Equiv.Perm (Fin m),
      prismPermTerm G₁ G₂ hN (AntipodalSphere.permCastSucc π')) =
      twoHemiParitySum G₁ hN + twoHemiParitySum G₂ hN := by
    simp only [prismPermTerm, twoHemiParitySum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    have h12 : (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) x 0) (AntipodalSphere.permCastSucc x_1) ∘ Fin.castSucc)) +
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) x 0 +
              Pi.single ((AntipodalSphere.permCastSucc x_1).symm (Fin.last m)) 1)
            (AntipodalSphere.permCastSucc x_1) ∘ Fin.castSucc)) =
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (AntipodalSphere.gridLabel (Nat.succ_pos m) G₁ hN ∘
            AntipodalSphere.kuhnVertex x x_1)) +
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (AntipodalSphere.gridLabel (Nat.succ_pos m) G₂ hN ∘
            AntipodalSphere.kuhnVertex x x_1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      have hstep_last :
          Fin.snoc (α := fun _ ↦ ℤ) b' 0 +
              Pi.single ((AntipodalSphere.permCastSucc π').symm (Fin.last m)) 1 =
            Fin.snoc (α := fun _ ↦ ℤ) b' 1 := by
        rw [AntipodalSphere.permCastSucc_symm_last]
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      have h1 :
          prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) (AntipodalSphere.permCastSucc π') ∘ Fin.castSucc =
          AntipodalSphere.gridLabel (Nat.succ_pos m) G₁ hN ∘ AntipodalSphere.kuhnVertex b' π' := by
        ext i : 1; simp [prismTopLabel, AntipodalSphere.gridLabel_def]
      have h2 :
          prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 1) (AntipodalSphere.permCastSucc π') ∘ Fin.castSucc =
          AntipodalSphere.gridLabel (Nat.succ_pos m) G₂ hN ∘ AntipodalSphere.kuhnVertex b' π' := by
        ext i : 1; simp [prismTopLabel, AntipodalSphere.gridLabel_def]
      rw [hstep_last, h1, h2]
    have h34 : (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) x 0) (AntipodalSphere.permCastSucc x_1) ∘ Fin.castSucc)) +
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) x 0 +
              Pi.single ((AntipodalSphere.permCastSucc x_1).symm (Fin.last m)) 1)
            (AntipodalSphere.permCastSucc x_1) ∘ Fin.castSucc)) =
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (AntipodalSphere.gridLabel (Nat.succ_pos m) (G₂ ∘ antipodePt) hN ∘
            AntipodalSphere.kuhnVertex x x_1)) +
      (∑ x ∈ AntipodalSphere.cubeGrid m N, ∑ x_1 : Equiv.Perm (Fin m),
        AntipodalSphere.labelAltZMod2 true
          (AntipodalSphere.gridLabel (Nat.succ_pos m) (G₁ ∘ antipodePt) hN ∘
            AntipodalSphere.kuhnVertex x x_1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      have hstep_last :
          Fin.snoc (α := fun _ ↦ ℤ) b' 0 +
              Pi.single ((AntipodalSphere.permCastSucc π').symm (Fin.last m)) 1 =
            Fin.snoc (α := fun _ ↦ ℤ) b' 1 := by
        rw [AntipodalSphere.permCastSucc_symm_last]
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      have h3 :
          prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 0) (AntipodalSphere.permCastSucc π') ∘ Fin.castSucc =
          AntipodalSphere.gridLabel (Nat.succ_pos m) (G₂ ∘ antipodePt) hN ∘
            AntipodalSphere.kuhnVertex b' π' := by
        ext i : 1; simp [prismBotLabel, AntipodalSphere.gridLabel_def]
      have h4 :
          prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
            (Fin.snoc (α := fun _ ↦ ℤ) b' 1) (AntipodalSphere.permCastSucc π') ∘ Fin.castSucc =
          AntipodalSphere.gridLabel (Nat.succ_pos m) (G₁ ∘ antipodePt) hN ∘
            AntipodalSphere.kuhnVertex b' π' := by
        ext i : 1; simp [prismBotLabel, AntipodalSphere.gridLabel_def]
      rw [hstep_last, h3, h4, add_comm]
    rw [h12, h34]
    ring
  have hlat_zero : (∑ π : Equiv.Perm (Fin (m + 1)), prismPermTerm G₁ G₂ hN π) =
      ∑ π' : Equiv.Perm (Fin m), prismPermTerm G₁ G₂ hN (AntipodalSphere.permCastSucc π') := by
    rcases m with _ | d
    · exact AntipodalSphere.sum_perm_zmod2_eq_sum_permCastSucc (prismPermTerm G₁ G₂ hN)
        fun π hπ ↦ False.elim
          (hπ ((Fin.eq_zero (π.symm (Fin.last 0))).trans (Fin.eq_zero (Fin.last 0)).symm))
    · rw [sum_perm_succ_split (prismPermTerm G₁ G₂ hN), add_eq_left]
      refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
      have hsnoc_step : ∀ (σ : Equiv.Perm (Fin (d + 1))) (b' : Fin (d + 1) → ℤ),
          Fin.snoc (α := fun _ ↦ ℤ) b' 0 +
              Pi.single ((liftPrismPerm c₀ σ).symm (Fin.last (d + 1))) 1 =
            Fin.snoc (α := fun _ ↦ ℤ) (b' + Pi.single c₀ 1) 0 := by
        intro σ b'
        rw [liftPrismPerm_symm_last]
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc, Pi.single_apply]
      have htele : ∀ (σ : Equiv.Perm (Fin (d + 1))),
          prismPermTerm G₁ G₂ hN (liftPrismPerm c₀ σ) =
            ∑ b'' ∈ AntipodalSphere.cubeGrid d N,
              ((AntipodalSphere.labelAltZMod2 true
                  (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                    (Fin.snoc (α := fun _ ↦ ℤ)
                      (c₀.insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b'') 0)
                    (liftPrismPerm c₀ σ) ∘ Fin.castSucc) +
                AntipodalSphere.labelAltZMod2 true
                  (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                    (Fin.snoc (α := fun _ ↦ ℤ)
                      (c₀.insertNth (α := fun _ ↦ ℤ) (N : ℤ) b'') 0)
                    (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) +
               (AntipodalSphere.labelAltZMod2 true
                  (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                    (Fin.snoc (α := fun _ ↦ ℤ)
                      (c₀.insertNth (α := fun _ ↦ ℤ) (N : ℤ) b'') 0)
                    (liftPrismPerm c₀ σ) ∘ Fin.castSucc) +
                AntipodalSphere.labelAltZMod2 true
                  (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                    (Fin.snoc (α := fun _ ↦ ℤ)
                      (c₀.insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b'') 0)
                    (liftPrismPerm c₀ σ) ∘ Fin.castSucc))) := by
        intro σ
        simp only [prismPermTerm]
        simp_rw [hsnoc_step]
        rw [AntipodalSphere.sum_cubeGrid_insertNth (N : ℤ) c₀]
        refine Finset.sum_congr rfl fun b'' _ ↦ ?_
        simp_rw [AntipodalSphere.insertNth_add_single]
        rw [Finset.sum_add_distrib,
            AntipodalSphere.sum_Ico_zmod2_add_succ (a := -(N : ℤ)) (b := (N : ℤ))
              (fun t ↦ AntipodalSphere.labelAltZMod2 true
                (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                  (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) t b'') 0)
                  (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) (by omega),
            AntipodalSphere.sum_Ico_zmod2_add_succ (a := -(N : ℤ)) (b := (N : ℤ))
              (fun t ↦ AntipodalSphere.labelAltZMod2 true
                (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                  (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) t b'') 0)
                  (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) (by omega)]
        ring
      simp_rw [htele, Finset.sum_add_distrib]
      have hpair_lbl : ∀ (σ : Equiv.Perm (Fin (d + 1))) (b'' : Fin d → ℤ) (s : ℤ),
          s = -(N : ℤ) ∨ s = (N : ℤ) →
          prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) (-s) (-b'' - 1)) 0)
              (liftPrismPerm c₀ (σ.trans Fin.revPerm)) ∘ Fin.castSucc =
            (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) s b'') 0)
              (liftPrismPerm c₀ σ) ∘ Fin.castSucc) ∘ Fin.revPerm := by
        intro σ b'' s hs
        ext i : 1
        simp only [Function.comp_apply, Fin.revPerm_apply]
        set v₁ := AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) s b'') 0)
          (liftPrismPerm c₀ σ) i.rev.castSucc
        set v₂ := AntipodalSphere.kuhnVertex
          (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) (-s) (-b'' - 1)) 0)
          (liftPrismPerm c₀ (σ.trans Fin.revPerm)) i.castSucc
        have hlast_eq : decide (v₂ (Fin.last (d + 1)) ≠ 0) =
            !decide (v₁ (Fin.last (d + 1)) ≠ 0) := by
          have hlast_arg : (Fin.last (d + 1) : Fin (d + 2)) =
              (c₀.castSucc).succAbove (Fin.last d) := by
            have hc₀ := c₀.isLt
            ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
            split_ifs <;> simp
            omega
          have hv1_l : v₁ (Fin.last (d + 1)) =
              if (σ (Fin.last d)).1 < i.rev.1 then 1 else 0 := by
            dsimp only [v₁]
            rw [AntipodalSphere.kuhnVertex_def, Fin.snoc_last, hlast_arg,
              liftPrismPerm_succAbove, Fin.val_castSucc, Fin.val_castSucc, zero_add]
          have hv2_l : v₂ (Fin.last (d + 1)) =
              if ((σ (Fin.last d)).rev).1 < i.1 then 1 else 0 := by
            dsimp only [v₂]
            rw [AntipodalSphere.kuhnVertex_def, Fin.snoc_last, hlast_arg,
              liftPrismPerm_succAbove, Equiv.trans_apply, Fin.revPerm_apply,
              Fin.val_castSucc, Fin.val_castSucc, zero_add]
          rw [hv1_l, hv2_l, Fin.val_rev, Fin.val_rev]
          have h1 := (σ (Fin.last d)).isLt
          have h2 := i.isLt
          split_ifs <;> simp <;> omega
        have hinit_neg : Fin.init v₂ = -Fin.init v₁ := by
          ext j
          refine Fin.succAboveCases c₀ ?_ (fun r ↦ ?_) j
          · have hv1_c : Fin.init v₁ c₀ = s := by
              dsimp only [v₁]
              simp [Fin.init, AntipodalSphere.kuhnVertex_def, liftPrismPerm]
            have hv2_c : Fin.init v₂ c₀ = -s := by
              have hi_le : i.1 ≤ d + 1 := Nat.le_of_lt_succ i.isLt
              dsimp only [v₂]
              simp [Fin.init, AntipodalSphere.kuhnVertex_def, liftPrismPerm, hi_le]
            simp [hv1_c, hv2_c]
          · have hr_arg : ((c₀.succAbove r).castSucc : Fin (d + 2)) =
                (c₀.castSucc).succAbove r.castSucc := by
              ext
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs <;> simp
            have hv1_r : Fin.init v₁ (c₀.succAbove r) =
                b'' r + if (σ r.castSucc).1 < i.rev.1 then 1 else 0 := by
              dsimp only [v₁, Fin.init]
              rw [AntipodalSphere.kuhnVertex_def, Fin.snoc_castSucc,
                Fin.insertNth_apply_succAbove, hr_arg, liftPrismPerm_succAbove]
              simp only [Fin.val_castSucc]
            have hv2_r : Fin.init v₂ (c₀.succAbove r) =
                (-b'' r - 1) + if ((σ r.castSucc).rev).1 < i.1 then 1 else 0 := by
              dsimp only [v₂, Fin.init]
              rw [AntipodalSphere.kuhnVertex_def, Fin.snoc_castSucc,
                Fin.insertNth_apply_succAbove, hr_arg, liftPrismPerm_succAbove]
              simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply, Equiv.trans_apply,
                Fin.revPerm_apply, Fin.val_castSucc]
            simp only [Pi.neg_apply, hv1_r, hv2_r, Fin.val_rev, Fin.val_rev]
            have h1 := (σ r.castSucc).isLt
            have h2 := i.isLt
            split_ifs <;> omega
        have hbf : AntipodalSphere.cubeBoundaryFactor (d + 1)
            (AntipodalSphere.scaleGrid hN (Fin.init v₁)) = 0 := by
          refine AntipodalSphere.cubeBoundaryFactor_eq_zero_of_sq_eq_one c₀ ?_
          have hv1_c : Fin.init v₁ c₀ = s := by
            dsimp only [v₁]
            simp [Fin.init, AntipodalSphere.kuhnVertex_def, liftPrismPerm]
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rcases hs with rfl | rfl <;> simp [hv1_c, neg_div, div_self hN0]
        have hsphere : AntipodalSphere.cubeToSphere (d + 1)
              (AntipodalSphere.scaleGrid hN (Fin.init v₂)) =
            antipodePt (AntipodalSphere.cubeToSphere (d + 1)
              (AntipodalSphere.scaleGrid hN (Fin.init v₁))) := by
          rw [hinit_neg, AntipodalSphere.scaleGrid_neg]
          apply Subtype.ext
          rw [antipodePt_val, AntipodalSphere.val_cubeToSphere,
            AntipodalSphere.val_cubeToSphere,
            AntipodalSphere.cubeToSphereVec_neg_of_cubeBoundaryFactor_eq_zero hbf,
            norm_neg, smul_neg]
        change prismBotLabel G₁ G₂ hN v₂ = prismTopLabel G₁ G₂ hN v₁
        dsimp only [prismBotLabel, prismTopLabel]
        rw [hsphere, antipodePt_involutive, hlast_eq]
        cases decide (v₁ (Fin.last (d + 1)) ≠ 0) <;> rfl
      have hpair_sum : ∀ (s : ℤ), s = -(N : ℤ) ∨ s = (N : ℤ) →
          (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ b'' ∈ AntipodalSphere.cubeGrid d N,
            AntipodalSphere.labelAltZMod2 true
              (prismBotLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) (-s) b'') 0)
                (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) =
          ∑ σ : Equiv.Perm (Fin (d + 1)), ∑ b'' ∈ AntipodalSphere.cubeGrid d N,
            AntipodalSphere.labelAltZMod2 true
              (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
                (Fin.snoc (α := fun _ ↦ ℤ) (c₀.insertNth (α := fun _ ↦ ℤ) s b'') 0)
                (liftPrismPerm c₀ σ) ∘ Fin.castSucc) := by
        intro s hs
        let erev : Equiv.Perm (Fin (d + 1)) ≃ Equiv.Perm (Fin (d + 1)) :=
          { toFun := fun σ ↦ σ.trans Fin.revPerm
            invFun := fun σ ↦ σ.trans Fin.revPerm
            left_inv := fun σ ↦ by ext; simp
            right_inv := fun σ ↦ by ext; simp }
        rw [← Fintype.sum_equiv erev _ _ (fun _ ↦ rfl)]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hmem_neg : ∀ b'' ∈ AntipodalSphere.cubeGrid d N,
            -b'' - 1 ∈ AntipodalSphere.cubeGrid d N := fun b'' hb'' ↦ by
          rw [AntipodalSphere.mem_cubeGrid] at hb'' ⊢
          intro c; have := hb'' c
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
        have hinv_neg : ∀ b'' : Fin d → ℤ, -(-b'' - 1) - 1 = b'' := fun b'' ↦ by
          ext c; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
        refine Finset.sum_bij' (fun b'' _ ↦ -b'' - 1) (fun b'' _ ↦ -b'' - 1)
          hmem_neg hmem_neg (fun b'' _ ↦ hinv_neg b'') (fun b'' _ ↦ hinv_neg b'') fun b'' _ ↦ ?_
        dsimp [erev]
        have hstep_lbl := hpair_lbl σ (-b'' - 1) s hs
        rw [hinv_neg b''] at hstep_lbl
        rw [hstep_lbl, AntipodalSphere.labelAltZMod2_comp_perm true _ Fin.revPerm]
      have h1 := hpair_sum (-(N : ℤ)) (Or.inl rfl)
      have h2 := hpair_sum (N : ℤ) (Or.inr rfl)
      simp only [neg_neg] at h1
      rw [h1, h2]
      generalize
        (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ b'' ∈ AntipodalSphere.cubeGrid d N,
          AntipodalSphere.labelAltZMod2 true
            (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ)
                (c₀.insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b'') 0)
              (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) = X
      generalize
        (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ b'' ∈ AntipodalSphere.cubeGrid d N,
          AntipodalSphere.labelAltZMod2 true
            (prismTopLabel G₁ G₂ hN ∘ AntipodalSphere.kuhnVertex
              (Fin.snoc (α := fun _ ↦ ℤ)
                (c₀.insertNth (α := fun _ ↦ ℤ) (N : ℤ) b'') 0)
              (liftPrismPerm c₀ σ) ∘ Fin.castSucc)) = Y
      revert X Y; decide
  have hzero_both : twoHemiParitySum G₁ hN + twoHemiParitySum G₂ hN = 0 :=
    heq_cast.symm.trans (hlat_zero.symm.trans hsum_all)
  calc twoHemiParitySum G₁ hN = twoHemiParitySum G₁ hN + 0 := (add_zero _).symm
    _ = twoHemiParitySum G₁ hN + (twoHemiParitySum G₁ hN + twoHemiParitySum G₂ hN) := by
          rw [hzero_both]
    _ = (twoHemiParitySum G₁ hN + twoHemiParitySum G₁ hN) + twoHemiParitySum G₂ hN := by ring
    _ = twoHemiParitySum G₂ hN := by rw [CharTwo.add_self_eq_zero, zero_add]

end TwoHemiParity

end Papers.arxiv_2406_12537
