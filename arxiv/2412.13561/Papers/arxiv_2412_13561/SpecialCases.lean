module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.EllipticMultisymmetric
public import PaperLib.Analysis.EllipticGamma.ThetaSpace
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Special Cases and Elliptic Weight Functions

Formalizes Section 4 of Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`, lines 1682--2014) under
standard Lean axioms.

## Main declarations

* **Zero-offset elliptic weight function**: `psiEllZeroOffsets`, `W_ellZeroOffsets`,
  `psiEllZeroOffsets_eq_W_ellZeroOffsets`.
* **Normalized elliptic weight function**: `kExt`, `zExt`, `posExt`, `psiEllNorm`,
  `psiEllNormFactor`, `psiEllNormFactor_mul_W_ellZeroOffsets`, `psiEllZeroOffsets_eq_norm`, and
  concrete non-vacuity witness `specialCases_nonvacuity`.
* **Konno's elliptic weight functions**: `naiveColorOfVec`, `konnoLabel`, `konnoK`, `konnoC`,
  `konnoW`, `konnoWNorm`, `konnoWNormRev`, `konnoWNorm_eq_konnoWNormRev`,
  `konnoWNormRev_eq_psiEllNorm`, `konnoW_mul_denom_eq_konnoWNorm`.
* **Rimányi--Tarasov--Varchenko (RTV) multiplicative elliptic weight function**: `rtvTheta`,
  `rtvThetaMul`, `rtvTheta_eq_rtvThetaMul`, `rtvTheta_neg`, `rtvP`, `rtvP_sub_eq_colorCount`,
  `rtvPsiEll`, `rtvW_ellNorm`, `psiEllNorm_eq_mul_rtvW_ellNorm`.

## Source correspondence

Compiled TeX `\eqref{ellipticweightfunction}`, `\eqref{normalizedellipticweightfunction}`,
`\eqref{dynamicalsymbolforweightfunction}`, `\eqref{ellipticweightfunctionKonno}`,
`\eqref{RTVellipticweightfunctions}`--`\eqref{cases}` in `IKhigherrank-arxiv.tex`.

## Formalization notes

In eqs. `\eqref{ellipticweightfunction}` (line 1703) and `\eqref{normalizedellipticweightfunction}`
(line 1744), the middle factor prints the subscript $i$ rather than $\widetilde{I}_a^{(p)}$ on
$z^{(p+1)}_{\sigma_{p+1}(\widetilde{I}_a^{(p)})}$, and `EllipticMultisymmetricDefs` uses the
corrected `oneIdxVal` lookup; eq. `\eqref{normalizedellipticweightfunction}` defines
$\boldsymbol{z}^{(M+1)} := \boldsymbol{w}^{(M)}$ with $\sigma_{M+1} = \mathrm{id}$.
-/

public section

namespace Papers.arxiv_2412_13561

open Complex
open scoped BigOperators Real

section PrivateHelpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem filter_split_aux {n : ℕ} (c₀ : Fin n) :
    Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < c₀.1 + 1)
        (Finset.univ.filter fun i : Fin n ↦ c₀.1 + 1 < i.1 + 1) ∧
      (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < c₀.1 + 1) ∪
        (Finset.univ.filter fun i : Fin n ↦ c₀.1 + 1 < i.1 + 1) = Finset.univ.erase c₀ :=
  ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega, by ext i; simp [Fin.ext_iff]⟩

private theorem prod_split_pos {n : ℕ} (c₀ : Fin n) (f : Fin n → ℂ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < c₀.1 + 1), f i) * f c₀ *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ c₀.1 + 1 < i.1 + 1), f i) = ∏ i : Fin n, f i := by
  have ⟨hd, hu⟩ := filter_split_aux c₀
  rw [mul_right_comm, ← Finset.prod_union hd, hu, Finset.prod_erase_mul _ _ (Finset.mem_univ c₀)]

private theorem card_split_pos {n : ℕ} (c₀ : Fin n) :
    1 + (Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < c₀.1 + 1).card +
      (Finset.univ.filter fun i : Fin n ↦ c₀.1 + 1 < i.1 + 1).card = n := by
  have ⟨hd, hu⟩ := filter_split_aux c₀
  rw [add_assoc, ← Finset.card_union_of_disjoint hd, hu,
    Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
  have := c₀.isLt; omega

private theorem prod_ite_lt_neg_one :
    ∀ n : ℕ, (∏ a : Fin n, ∏ b : Fin n, if a < b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ n.choose 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun b _ ↦
      ite_eq_right (not_lt_of_ge (Fin.le_last b))), mul_one]
    have hs (a : Fin n) : (∏ b : Fin (n + 1), if a.castSucc < b then (-1 : ℂ) else 1) =
        (-1 : ℂ) * ∏ b : Fin n, if a < b then (-1 : ℂ) else 1 := by
      rw [Fin.prod_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last a), mul_comm]; congr 1
    simp_rw [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_ite_lt_neg_one n, ← pow_add, Nat.choose_succ_succ, Nat.choose_one_right]

private theorem prod_lt_rev_eq {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ a : Fin n, ∏ b : Fin n, if a < b then f a b else 1) =
      ∏ x : Fin n, ∏ y : Fin n, if x < y then f y.rev x.rev else 1 := by
  have h1 (g : Fin n → Fin n → ℂ) : (∏ a : Fin n, ∏ b : Fin n, if a < b then g a b else 1) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p.1 p.2 := by
    rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
  rw [h1, h1]; exact Finset.prod_bij (fun p _ ↦ (p.2.rev, p.1.rev))
    (fun _ hp ↦ by simpa [Fin.rev_lt_rev] using hp)
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.2 h.1)
    (fun ⟨x, y⟩ hxy ↦ ⟨(y.rev, x.rev), by
      simpa [Fin.rev_lt_rev] using (Finset.mem_filter.mp hxy).2, by simp⟩) fun _ _ ↦ by simp

private noncomputable def vandProd (τ γ : ℂ) {n : ℕ} (v : Fin n → ℂ) : ℂ :=
  ∏ a : Fin n, ∏ b : Fin n,
    if a < b then ellipticTheta τ (v a - v b + γ) / ellipticTheta τ (v a - v b) else 1

private theorem dyn_theta_sub_ne_zero {τ γ : ℂ} (hτ : 0 < τ.im) {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) {i j : Fin N} (hij : i ≠ j) (d : ℤ) :
    ellipticTheta τ (lam i - lam j + γ * (d : ℂ)) ≠ 0 := by
  rw [show lam i - lam j + γ * (d : ℂ) = lam i - lam j + (d : ℂ) * γ by ring]
  exact hlam.theta_sub_add_int_mul_ne_zero hτ hij d

private theorem cexp_mul_int (w : ℂ) (d : ℤ) : cexp (w * (d : ℂ)) = cexp w ^ d := by
  rw [mul_comm, Complex.exp_int_mul]

end PrivateHelpers

/-! ### 1. Zero-offset elliptic weight function (eq. (39), \eqref{ellipticweightfunction}) -/

section ZeroOffsetWeight

/-- Specialization of `psiEll` to zero boundary offsets $L_q^{\mathrm{I}} = L_q^{\mathrm{II}} = 0$
(Section 4, eq. `\eqref{ellipticweightfunction}`). -/
noncomputable def psiEllZeroOffsets (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  psiEll τ γ k 0 0 L_top z (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) w_top I lam

theorem psiEllZeroOffsets_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    psiEllZeroOffsets τ γ k L_top z w_top I lam =
      psiEll τ γ k 0 0 L_top z (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) w_top I lam := by rfl

/-- Explicit zero-offset elliptic weight function (Section 4, eq. `\eqref{ellipticweightfunction}`).
-/
noncomputable def W_ellZeroOffsets (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
  let cc p a := colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) (elemI I p a)
  ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) * ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    (∏ r : Fin m, ellLayerWeight τ γ (z r.castSucc ∘ σ r.castSucc) (z r.succ ∘ σ r.succ)
      (elemTildeI 0 0 L_top I r) lam r.succ.castSucc (fun a ↦ col (elemI I r.castSucc a))
      (fun a ↦ cc r.castSucc a (col (elemI I r.castSucc a)))
      (fun a ↦ cc r.castSucc a r.succ.castSucc)) *
    ellLayerWeight τ γ (z (Fin.last m) ∘ σ (Fin.last m)) w_top (elemI I (Fin.last m)) lam
      (Fin.last (m + 1)) (fun a ↦ col (elemI I (Fin.last m) a))
      (fun a ↦ cc (Fin.last m) a (col (elemI I (Fin.last m) a)))
      (fun a ↦ cc (Fin.last m) a (Fin.last (m + 1)))

theorem W_ellZeroOffsets_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    W_ellZeroOffsets τ γ k L_top z w_top I lam =
      let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
      let cc p a := colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) (elemI I p a)
      ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
        ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
          (∏ r : Fin m, ellLayerWeight τ γ (z r.castSucc ∘ σ r.castSucc) (z r.succ ∘ σ r.succ)
            (elemTildeI 0 0 L_top I r) lam r.succ.castSucc (fun a ↦ col (elemI I r.castSucc a))
            (fun a ↦ cc r.castSucc a (col (elemI I r.castSucc a)))
            (fun a ↦ cc r.castSucc a r.succ.castSucc)) *
          ellLayerWeight τ γ (z (Fin.last m) ∘ σ (Fin.last m)) w_top (elemI I (Fin.last m)) lam
            (Fin.last (m + 1)) (fun a ↦ col (elemI I (Fin.last m) a))
            (fun a ↦ cc (Fin.last m) a (col (elemI I (Fin.last m) a)))
            (fun a ↦ cc (Fin.last m) a (Fin.last (m + 1))) := by rfl

/-- Zero-offset elliptic weight formula (Section 4, eq. `\eqref{ellipticweightfunction}`):
specialization of `psiEll_eq_W_ell` at $L_q^{\mathrm{I}} = L_q^{\mathrm{II}} = 0$. -/
theorem psiEllZeroOffsets_eq_W_ellZeroOffsets {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (hlam : IsGenericDynParam τ γ lam)
    (hz : ∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) :
    psiEllZeroOffsets τ γ k L_top z w_top I lam = W_ellZeroOffsets τ γ k L_top z w_top I lam := by
  rw [psiEllZeroOffsets_def, psiEll_eq_W_ell hτ k 0 0 L_top z _ _ w_top I hI hlam hz,
    W_ell_def, W_ellZeroOffsets_def]; dsimp only
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_) ?_)
  · rw [shiftedLambdaOfColor_def, shiftedLambda_def,
      Finset.sum_eq_zero (fun q _ ↦ by split_ifs <;> simp), add_zero]
    exact ellLayerWeight_congr τ γ rfl (by simp)
      (fun _ _ h ↦ congrArg (z r.castSucc ∘ σ r.castSucc) (Fin.ext h))
      (fun i j hij ↦ by simpa [show i = ⟨0 + j.1, by simp⟩ from Fin.ext (by simp [hij])] using
        mergedVarFin_mid (Fin.elim0 : Fin 0 → ℂ) (z r.succ ∘ σ r.succ) (Fin.elim0 : Fin 0 → ℂ) j)
      (fun _ _ h ↦ congrArg (elemTildeI 0 0 L_top I r) (Fin.ext h)) lam r.succ.castSucc
      (fun _ _ h ↦ by rw [Fin.ext h]) (fun _ _ h ↦ by rw [Fin.ext h, colorCount_zero_offsets])
      (fun _ _ h ↦ by rw [Fin.ext h, colorCount_zero_offsets])
  · exact ellLayerWeight_congr τ γ rfl rfl
      (fun _ _ h ↦ congrArg (z (Fin.last m) ∘ σ (Fin.last m)) (Fin.ext h))
      (fun _ _ h ↦ congrArg w_top (Fin.ext h))
      (fun _ _ h ↦ by rw [Fin.ext h, leftOffset_last]; simp) lam (Fin.last (m + 1))
      (fun _ _ h ↦ by rw [Fin.ext h]) (fun _ _ h ↦ by rw [Fin.ext h])
      (fun _ _ h ↦ by rw [Fin.ext h])

end ZeroOffsetWeight

/-!
### 2. Normalized elliptic weight function
(eq. (40), \eqref{normalizedellipticweightfunction}) and non-vacuity
-/

section NormalizedWeight

/-- Extended multiplicity tuple `(k 0, ..., k (Fin.last m), L_top)` on `Fin (m + 2)`. -/
def kExt {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ) : Fin (m + 2) → ℕ := Fin.lastCases L_top k

@[simp, grind =] theorem kExt_castSucc {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (p : Fin (m + 1)) : kExt k L_top p.castSucc = k p := by simp [kExt]

@[simp, grind =] theorem kExt_last {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ) :
    kExt k L_top (Fin.last (m + 1)) = L_top := by simp [kExt]

/-- Extended spectral parameters: `z p ∘ σ p` on `p.castSucc`, and `w_top` on `Fin.last (m + 1)`.
-/
def zExt {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin L_top → ℂ) (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :
    (p : Fin (m + 2)) → Fin (kExt k L_top p) → ℂ :=
  Fin.lastCases (motive := fun p ↦ Fin (kExt k L_top p) → ℂ)
    (fun i ↦ w_top (Fin.cast (kExt_last k L_top) i))
    (fun p a ↦ z p (σ p (Fin.cast (kExt_castSucc k L_top p) a)))

@[simp, grind =] theorem zExt_castSucc {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (p : Fin (m + 1))
    (a : Fin (kExt k L_top p.castSucc)) :
    zExt z w_top σ p.castSucc a = z p (σ p (Fin.cast (kExt_castSucc k L_top p) a)) := by simp [zExt]

@[simp, grind =] theorem zExt_last {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (i : Fin (kExt k L_top (Fin.last (m + 1)))) :
    zExt z w_top σ (Fin.last (m + 1)) i = w_top (Fin.cast (kExt_last k L_top) i) := by simp [zExt]

private theorem zExt_succ_last {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (b : Fin (kExt k L_top (Fin.last m).succ)) :
    zExt z w_top σ (Fin.last m).succ b = w_top (Fin.cast (kExt_last k L_top) b) := zExt_last ..

private theorem zExt_succ_castSucc {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (q : Fin m)
    (b : Fin (kExt k L_top q.castSucc.succ)) : zExt z w_top σ q.castSucc.succ b =
      z q.succ (σ q.succ (Fin.cast (kExt_castSucc k L_top q.succ) b)) :=
  zExt_castSucc z w_top σ q.succ b

/-- Unified 1-indexed position tuple: `elemTildeI 0 0 L_top I` on `Fin m`, and
`elemI I (Fin.last m)` on `Fin.last m`. -/
def posExt {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) :
    (p : Fin (m + 1)) → Fin (k p) → ℕ :=
  Fin.lastCases (motive := fun p ↦ Fin (k p) → ℕ)
    (fun a ↦ elemI I (Fin.last m) a) (fun q a ↦ elemTildeI (0 : Fin m → ℕ) 0 L_top I q a)

@[simp, grind =] theorem posExt_castSucc {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (q : Fin m) (a : Fin (k q.castSucc)) :
    posExt L_top I q.castSucc a = elemTildeI (0 : Fin m → ℕ) 0 L_top I q a := by simp [posExt]

@[simp, grind =] theorem posExt_last {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (a : Fin (k (Fin.last m))) :
    posExt L_top I (Fin.last m) a = elemI I (Fin.last m) a := by simp [posExt]

theorem posExt_mem_Icc {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1)) (a : Fin (k p)) :
    posExt L_top I p a ∈ Finset.Icc 1 (kExt k L_top p.succ) := by
  refine Fin.lastCases (fun a ↦ ?_) (fun q a ↦ ?_) p a
  · rw [posExt_last, Fin.succ_last, kExt_last]
    have hhat := elemI_last_mem_hatI hI a
    rw [leftOffset_last, topRightCoord_def] at hhat; simpa [Finset.mem_Icc] using hhat
  · rw [posExt_castSucc, Fin.succ_castSucc, kExt_castSucc]; simpa using elemTildeI_mem_Icc hI q a

/-- Normalized elliptic weight function $\psi^{\mathrm{norm}}$ (Section 4, eq.
`\eqref{normalizedellipticweightfunction}`). -/
noncomputable def psiEllNorm (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)), ∏ p : Fin (m + 1),
    (∏ a : Fin (k p), let za := z p (σ p a); let s := elemI I p a; let pos := posExt L_top I p a
      let cc := colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) s
      (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ i.1 + 1 < pos),
        ellipticTheta τ (za - zExt z w_top σ p.succ i)) *
      ellipticTheta τ (za - oneIdxVal (zExt z w_top σ p.succ) pos + lam p.succ - lam (col s) +
        γ * ((cc (col s) : ℤ) - (cc p.succ : ℤ) - 1)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ pos < i.1 + 1),
        ellipticTheta τ (za - zExt z w_top σ p.succ i - γ))) *
    (∏ a : Fin (k p), ∏ b : Fin (k p), if a < b then ellipticTheta τ
      (z p (σ p a) - z p (σ p b) + γ) / ellipticTheta τ (z p (σ p a) - z p (σ p b)) else 1)

theorem psiEllNorm_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : psiEllNorm τ γ k L_top z w_top I lam =
      let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)), ∏ p : Fin (m + 1),
        (∏ a : Fin (k p), let za := z p (σ p a); let s := elemI I p a; let pos := posExt L_top I p a
          let cc := colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) s
          (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ i.1 + 1 < pos),
            ellipticTheta τ (za - zExt z w_top σ p.succ i)) *
          ellipticTheta τ (za - oneIdxVal (zExt z w_top σ p.succ) pos + lam p.succ - lam (col s) +
            γ * ((cc (col s) : ℤ) - (cc p.succ : ℤ) - 1)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ pos < i.1 + 1),
            ellipticTheta τ (za - zExt z w_top σ p.succ i - γ))) *
        (∏ a : Fin (k p), ∏ b : Fin (k p), if a < b then ellipticTheta τ
          (z p (σ p a) - z p (σ p b) + γ) / ellipticTheta τ (z p (σ p a) - z p (σ p b)) else 1) :=
  by rfl

/-- Normalization denominator product relating `W_ellZeroOffsets` to `psiEllNorm`. -/
noncomputable def psiEllNormFactor (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
  ∏ p : Fin (m + 1), ∏ a : Fin (k p), ellipticTheta τ (lam (col (elemI I p a)) - lam p.succ +
    γ * (1 - (colorCount 0 0 L_top col (Fin.last m) (elemI I p a) (col (elemI I p a)) : ℤ)))

theorem psiEllNormFactor_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : psiEllNormFactor τ γ k L_top I lam =
      let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
      ∏ p : Fin (m + 1), ∏ a : Fin (k p), ellipticTheta τ (lam (col (elemI I p a)) - lam p.succ +
        γ * (1 - (colorCount 0 0 L_top col (Fin.last m) (elemI I p a)
          (col (elemI I p a)) : ℤ))) := by rfl

/-- At zero offsets, the reconstructed color at `elemI I p a` is strictly below `p.succ`. -/
theorem colorOfLabel_elemI_ne_succ {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    {I : Fin (m + 1) → Finset ℕ} (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1))
    (a : Fin (k p)) : colorOfLabel (0 : Fin m → ℕ) 0 L_top I (elemI I p a) ≠ p.succ := by
  have hr_hat := hI.subset_hatI p (elemI_mem hI p a)
  have hr0 : elemI I p a ∈ Finset.Icc 1 (totalCoords (0 : Fin m → ℕ) 0 L_top) := by
    simpa [hatI_zero] using hatI_anti (0 : Fin m → ℕ) 0 L_top (Fin.zero_le p) hr_hat
  have hle := (colorOfLabel_le_iff_mem hI hr0 ((mem_hatI_iff_le_coordLayer hr0 p).mp hr_hat)).mpr
    (elemI_mem hI p a)
  intro h; have hv := congrArg Fin.val h; rw [Fin.val_succ] at hv; omega

theorem psiEllNormFactor_ne_zero {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (hlam : IsGenericDynParam τ γ lam) :
    psiEllNormFactor τ γ k L_top I lam ≠ 0 := by
  rw [psiEllNormFactor_def]
  refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  simpa using dyn_theta_sub_ne_zero hτ hlam (colorOfLabel_elemI_ne_succ hI p a)
    (1 - (colorCount 0 0 L_top (colorOfLabel 0 0 L_top I) (Fin.last m)
      (elemI I p a) (colorOfLabel 0 0 L_top I (elemI I p a)) : ℤ))

private theorem ellNorm_layer_cancel {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (hlam : IsGenericDynParam τ γ lam)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (p : Fin (m + 1)) {L' : ℕ}
    (hk : L' = kExt k L_top p.succ) (y : Fin L' → ℂ) (pos : Fin (k p) → ℕ)
    (hy : ∀ i j, i.1 = j.1 → y i = zExt z w_top σ p.succ j)
    (hpos : ∀ a, pos a = posExt L_top I p a) :
    let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I
    let cc a l := colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) (elemI I p a) l
    (∏ a : Fin (k p), ellipticTheta τ (lam (col (elemI I p a)) - lam p.succ +
        γ * (1 - (cc a (col (elemI I p a)) : ℤ)))) *
      ellLayerWeight τ γ (z p ∘ σ p) y pos lam p.succ (fun a ↦ col (elemI I p a))
        (fun a ↦ cc a (col (elemI I p a))) (fun a ↦ cc a p.succ) =
    (∏ a : Fin (k p),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ i.1 + 1 < posExt L_top I p a),
        ellipticTheta τ (z p (σ p a) - zExt z w_top σ p.succ i)) *
      ellipticTheta τ (z p (σ p a) - oneIdxVal (zExt z w_top σ p.succ) (posExt L_top I p a) +
        lam p.succ - lam (col (elemI I p a)) +
        γ * ((cc a (col (elemI I p a)) : ℤ) - (cc a p.succ : ℤ) - 1)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ posExt L_top I p a < i.1 + 1),
        ellipticTheta τ (z p (σ p a) - zExt z w_top σ p.succ i - γ))) *
    vandProd τ γ (z p ∘ σ p) := by
  subst hk; obtain rfl : y = zExt z w_top σ p.succ := funext fun i ↦ hy i i rfl
  obtain rfl : pos = posExt L_top I p := funext hpos; intro col cc
  rw [ellLayerWeight_def, vandProd, ← mul_assoc]; congr 1
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hne := dyn_theta_sub_ne_zero hτ hlam (colorOfLabel_elemI_ne_succ hI p a)
    (1 - (cc a (col (elemI I p a)) : ℤ))
  change ellipticTheta τ (lam (col (elemI I p a)) - lam p.succ +
    γ * ((1 - (cc a (col (elemI I p a)) : ℤ) : ℤ) : ℂ)) ≠ 0 at hne
  simp only [Function.comp_apply]; push_cast at hne ⊢; field_simp [hne]

/-- Multiplying `W_ellZeroOffsets` by `psiEllNormFactor` clears the dynamical denominators and
produces `ellipticTheta τ γ ^ (∑ p, k p) * psiEllNorm`. -/
theorem psiEllNormFactor_mul_W_ellZeroOffsets {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (hlam : IsGenericDynParam τ γ lam) :
    psiEllNormFactor τ γ k L_top I lam * W_ellZeroOffsets τ γ k L_top z w_top I lam =
      ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) * psiEllNorm τ γ k L_top z w_top I lam := by
  rw [psiEllNormFactor_def, W_ellZeroOffsets_def, psiEllNorm_def]; dsimp only
  rw [mul_left_comm _ (ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p))]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := m),
    mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_) ?_
  · simpa [vandProd] using ellNorm_layer_cancel hτ k L_top z w_top I hI hlam σ r.castSucc
      (kExt_castSucc k L_top r.succ).symm (z r.succ ∘ σ r.succ) (elemTildeI 0 0 L_top I r)
      (fun _ _ h ↦ by rw [zExt_succ_castSucc]; exact congrArg (z r.succ ∘ σ r.succ) (Fin.ext h))
      (fun a ↦ (posExt_castSucc L_top I r a).symm)
  · simpa [vandProd] using ellNorm_layer_cancel hτ k L_top z w_top I hI hlam σ (Fin.last m)
      (kExt_last k L_top).symm w_top (elemI I (Fin.last m))
      (fun _ _ h ↦ by rw [zExt_succ_last]; exact congrArg w_top (Fin.ext h))
      (fun a ↦ (posExt_last L_top I a).symm)

/-- Normalized weight-function representation of `psiEllZeroOffsets` (Section 4, eq.
`\eqref{normalizedellipticweightfunction}`). -/
theorem psiEllZeroOffsets_eq_norm {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (hlam : IsGenericDynParam τ γ lam)
    (hz : ∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) :
    psiEllZeroOffsets τ γ k L_top z w_top I lam =
      (ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) / psiEllNormFactor τ γ k L_top I lam) *
        psiEllNorm τ γ k L_top z w_top I lam := by
  have hne := psiEllNormFactor_ne_zero hτ k L_top I hI hlam
  rw [psiEllZeroOffsets_eq_W_ellZeroOffsets hτ k L_top z w_top I hI hlam hz]
  have hmul := psiEllNormFactor_mul_W_ellZeroOffsets hτ k L_top z w_top I hI hlam
  field_simp [hne]; rw [mul_comm _ (psiEllNormFactor _ _ _ _ _ _), hmul]

private theorem int_trichotomy_real (n : ℤ) : (n : ℝ) ≤ -1 ∨ (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  exacts [Or.inl (by exact_mod_cast (by omega : n ≤ -1)), Or.inr (Or.inl (by norm_num)),
    Or.inr (Or.inr (by exact_mod_cast (by omega : 1 ≤ n)))]

/-- Non-vacuity witness for `psiEllZeroOffsets_eq_W_ellZeroOffsets`,
`psiEllNormFactor_mul_W_ellZeroOffsets`, and `psiEllZeroOffsets_eq_norm` on a non-degenerate
`m = 1` ($\mathfrak{gl}_3$) configuration at $\tau = i$, $\gamma = 1 / 2$, `k = ![1, 2]`,
`L_top = 3`. -/
theorem specialCases_nonvacuity :
    let τ : ℂ := Complex.I; let γ : ℂ := 1 / 2; let k : Fin 2 → ℕ := ![1, 2]; let L_top := 3
    let I : Fin 2 → Finset ℕ := ![{1}, {1, 3}]
    let z : (p : Fin 2) → Fin (k p) → ℂ := fun _ a ↦ (a.1 : ℂ) / 2
    let lam : Fin 3 → ℂ := fun j ↦
      if j = 0 then 0 else if j = 1 then (1 / 3 : ℂ) * Complex.I else (1 / 5 : ℂ) * Complex.I
    0 < τ.im ∧ IsFodaManabeLabel k 0 0 L_top I ∧ IsGenericDynParam τ γ lam ∧
      (∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) ∧
      psiEllNormFactor τ γ k L_top I lam ≠ 0 := by
  dsimp only; have hτ : (0 : ℝ) < Complex.I.im := by simp
  have hI : IsFodaManabeLabel ![1, 2] (0 : Fin 1 → ℕ) 0 3 ![{1}, {1, 3}] := by
    rw [isFodaManabeLabel_iff]; refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
    · fin_cases p <;> simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def,
        Finset.subset_iff]
    · fin_cases p <;> simp
    · fin_cases q; simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def]
  have hlam : IsGenericDynParam Complex.I (1 / 2) (fun j : Fin 3 ↦
      if j = 0 then 0 else if j = 1 then (1 / 3 : ℂ) * Complex.I else (1 / 5 : ℂ) * Complex.I) := by
    rw [isGenericDynParam_iff]; intro a b hab _ hm
    obtain ⟨_, n, hmn⟩ := EllipticGamma.mem_periodLattice_iff.mp hm
    have him := congrArg Complex.im hmn; fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | (simp [Complex.add_im, Complex.sub_im, Complex.mul_im] at him;
         rcases int_trichotomy_real n with h | h | h <;> linarith)
  have hz : ∀ (p : Fin 2) (a b : Fin ((![1, 2] : Fin 2 → ℕ) p)), a ≠ b →
      ((a.1 : ℂ) / 2) - ((b.1 : ℂ) / 2) ∉ EllipticGamma.periodLattice Complex.I := by
    intro p a b hab hm; obtain ⟨m, _, hmn⟩ := EllipticGamma.mem_periodLattice_iff.mp hm
    have hre := congrArg Complex.re hmn; fin_cases p
    · fin_cases a; fin_cases b; exact absurd rfl hab
    · fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | (simp [Complex.add_re, Complex.mul_re] at hre;
           rcases int_trichotomy_real m with h | h | h <;> linarith)
  exact ⟨hτ, hI, hlam, hz, psiEllNormFactor_ne_zero hτ ![1, 2] 3 ![{1}, {1, 3}] hI hlam⟩

end NormalizedWeight

/-! ### 3. Konno's elliptic weight function (`konnoW`, `konnoWNorm`, `konnoWNormRev`) -/

section KonnoWeight

/-- 1-indexed global naive color function induced by `μ : Fin L_top → Fin (m + 2)`. -/
def naiveColorOfVec {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (r : ℕ) : Fin (m + 2) :=
  oneIdxVal μ r

theorem naiveColorOfVec_def {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (r : ℕ) :
    naiveColorOfVec μ r = oneIdxVal μ r := by rfl

/-- Foda--Manabe label tuple extracted from a naive coloring vector `μ`. -/
def konnoLabel {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) : Fin (m + 1) → Finset ℕ :=
  fodaManabeSet (0 : Fin m → ℕ) 0 L_top (naiveColorOfVec μ)

theorem konnoLabel_def {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) :
    konnoLabel μ = fodaManabeSet (0 : Fin m → ℕ) 0 L_top (naiveColorOfVec μ) := by rfl

/-- Layer multiplicities $\lambda^{(p)} = |I^{(p)}|$ associated with `konnoLabel μ`. -/
def konnoK {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (p : Fin (m + 1)) : ℕ :=
  (konnoLabel μ p).card

theorem konnoK_def {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (p : Fin (m + 1)) :
    konnoK μ p = (konnoLabel μ p).card := by rfl

theorem isFodaManabeLabel_konnoLabel {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) :
    IsFodaManabeLabel (konnoK μ) (0 : Fin m → ℕ) 0 L_top (konnoLabel μ) := by
  rw [isFodaManabeLabel_iff]; refine ⟨fun p r hr ↦ ?_, fun _ ↦ rfl, fun q r hr ↦ ?_⟩
  · rw [konnoLabel_def, mem_fodaManabeSet_iff] at hr; exact hr.1
  · rw [Finset.mem_inter, konnoLabel_def, mem_fodaManabeSet_iff] at hr
    rw [konnoLabel_def, mem_fodaManabeSet_iff]; exact ⟨hr.2, hr.1.2.trans (Nat.le_succ _)⟩

theorem colorOfLabel_konnoLabel {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 L_top) :
    colorOfLabel (0 : Fin m → ℕ) 0 L_top (konnoLabel μ) r = naiveColorOfVec μ r := by
  refine colorOfLabel_fodaManabeSet (L_I := (0 : Fin m → ℕ)) (L_II := 0) (L_top := L_top)
    (fun s hs ↦ ?_) (by simpa [totalCoords_def] using hr)
  have hlayer : coordLayer (0 : Fin m → ℕ) 0 L_top s = Fin.last m := by
    rw [coordLayer_eq_iff hs]; refine ⟨?_, fun q hq ↦ absurd hq.symm (Fin.castSucc_lt_last q).ne⟩
    simpa [hatI_last, leftOffset_def, topRightCoord_def, totalCoords_def] using hs
  rw [hlayer, Fin.val_last]; exact Nat.le_of_lt_succ (naiveColorOfVec μ s).2

theorem colorOfLabel_konnoLabel_succ {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (j : Fin L_top) :
    colorOfLabel (0 : Fin m → ℕ) 0 L_top (konnoLabel μ) (j.1 + 1) = μ j := by
  rw [colorOfLabel_konnoLabel μ (Finset.mem_Icc.mpr ⟨by omega, j.2⟩), naiveColorOfVec_def,
    oneIdxVal_of_mem _ ⟨by omega, j.2⟩]; rfl

/-- Extended 1-indexed coordinate $i_a^{(p)}$ on `Fin (kExt k L_top p)` (`elemI` for `p ≤ m`,
`b.1 + 1` for `p = m + 1`). -/
def elemIExt {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) :
    (p : Fin (m + 2)) → Fin (kExt k L_top p) → ℕ :=
  Fin.lastCases (motive := fun p ↦ Fin (kExt k L_top p) → ℕ)
    (fun i ↦ (Fin.cast (kExt_last k L_top) i).1 + 1)
    (fun p a ↦ elemI I p (Fin.cast (kExt_castSucc k L_top p) a))

@[simp, grind =] theorem elemIExt_castSucc {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (p : Fin (m + 1)) (a : Fin (kExt k L_top p.castSucc)) :
    elemIExt L_top I p.castSucc a = elemI I p (Fin.cast (kExt_castSucc k L_top p) a) := by
  simp [elemIExt]

@[simp, grind =] theorem elemIExt_last {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (i : Fin (kExt k L_top (Fin.last (m + 1)))) :
    elemIExt L_top I (Fin.last (m + 1)) i = (Fin.cast (kExt_last k L_top) i).1 + 1 := by
  simp [elemIExt]

private theorem elemIExt_succ_last {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (b : Fin (kExt k L_top (Fin.last m).succ)) :
    elemIExt L_top I (Fin.last m).succ b = b.1 + 1 := by
  change elemIExt L_top I (Fin.last (m + 1)) b = _; rw [elemIExt_last]; rfl

private theorem elemIExt_succ_castSucc {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (q : Fin m) (b : Fin (kExt k L_top q.castSucc.succ)) :
    elemIExt L_top I q.castSucc.succ b =
      elemI I q.succ (Fin.cast (kExt_castSucc k L_top q.succ) b) :=
  elemIExt_castSucc L_top I q.succ b

theorem elemIExt_eq_iff {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1)) (a : Fin (k p))
    (b : Fin (kExt k L_top p.succ)) :
    elemIExt L_top I p.succ b = elemI I p a ↔ b.1 + 1 = posExt L_top I p a := by
  revert b; refine Fin.lastCases (fun a b ↦ ?_) (fun q a b ↦ ?_) p a
  · rw [posExt_last, elemIExt_succ_last]
  · rw [posExt_castSucc, elemIExt_succ_castSucc]; exact elemTildeI_zero_offsets_eq_iff hI q a _

theorem elemIExt_lt_iff {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1)) (a : Fin (k p))
    (b : Fin (kExt k L_top p.succ)) :
    elemIExt L_top I p.succ b < elemI I p a ↔ b.1 + 1 < posExt L_top I p a := by
  revert b; refine Fin.lastCases (fun a b ↦ ?_) (fun q a b ↦ ?_) p a
  · rw [posExt_last, elemIExt_succ_last]
  · rw [posExt_castSucc, elemIExt_succ_castSucc]; exact elemTildeI_zero_offsets_lt_iff hI q a _

theorem elemIExt_gt_iff {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}
    (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1)) (a : Fin (k p))
    (b : Fin (kExt k L_top p.succ)) :
    elemI I p a < elemIExt L_top I p.succ b ↔ posExt L_top I p a < b.1 + 1 := by
  revert b; refine Fin.lastCases (fun a b ↦ ?_) (fun q a b ↦ ?_) p a
  · rw [posExt_last, elemIExt_succ_last]
  · rw [posExt_castSucc, elemIExt_succ_castSucc]; exact elemTildeI_zero_offsets_gt_iff hI q a _

/-- Konno's dynamical shift coefficient $C_{\mu_s, l+1}(s)$ (Section 4, lines 1794--1799). -/
def konnoC {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (c l_next : Fin (m + 2)) (s : ℕ) : ℤ :=
  ((Finset.univ.filter fun j : Fin L_top ↦ s ≤ j.1 + 1 ∧ μ j = c).card : ℤ) -
    ((Finset.univ.filter fun j : Fin L_top ↦ s < j.1 + 1 ∧ μ j = l_next).card : ℤ) - 1

theorem konnoC_def {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (c l_next : Fin (m + 2)) (s : ℕ) :
    konnoC μ c l_next s =
      ((Finset.univ.filter fun j : Fin L_top ↦ s ≤ j.1 + 1 ∧ μ j = c).card : ℤ) -
        ((Finset.univ.filter fun j : Fin L_top ↦ s < j.1 + 1 ∧ μ j = l_next).card : ℤ) - 1 :=
  by rfl

/-- Konno's unnormalized elliptic weight function $\widetilde{W}_I$ (Section 4,
eq. `\eqref{ellipticweightfunctionKonno}`), parameterized by quasi-period shift $\gamma$. -/
noncomputable def konnoW (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) : ℂ :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
    (∏ a : Fin (konnoK μ p),
      let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
      let C := konnoC μ c p.succ s; let νa := ν p (σ p a)
      let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
      (ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) * ellipticTheta τ γ /
        (ellipticTheta τ (νb - νa + γ) * ellipticTheta τ (P c - P p.succ - γ * (C : ℂ)))) *
      (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
          s < elemIExt L_top (konnoLabel μ) p.succ b),
        ellipticTheta τ (zExt ν u σ p.succ b - νa) /
          ellipticTheta τ (zExt ν u σ p.succ b - νa + γ))) *
    (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
      (ν p (σ p a) - ν p (σ p b) - γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1)

theorem konnoW_def (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) :
    konnoW τ γ μ ν u P = ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
      (∏ a : Fin (konnoK μ p),
        let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
        let C := konnoC μ c p.succ s; let νa := ν p (σ p a)
        let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
        (ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) * ellipticTheta τ γ /
          (ellipticTheta τ (νb - νa + γ) * ellipticTheta τ (P c - P p.succ - γ * (C : ℂ)))) *
        (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
            s < elemIExt L_top (konnoLabel μ) p.succ b),
          ellipticTheta τ (zExt ν u σ p.succ b - νa) /
            ellipticTheta τ (zExt ν u σ p.succ b - νa + γ))) *
      (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
        (ν p (σ p a) - ν p (σ p b) - γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1) :=
  by rfl

/-- Konno's normalized elliptic weight function $\widetilde{W}_I^{\mathrm{norm}}$ (Section 4,
lines 1815--1843), parameterized by quasi-period shift $\gamma$. -/
noncomputable def konnoWNorm (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) : ℂ :=
  (-1 : ℂ) ^ (∑ p : Fin (m + 1), konnoK μ p * kExt (konnoK μ) L_top p.succ) *
    ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
      (∏ a : Fin (konnoK μ p),
        let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
        let C := konnoC μ c p.succ s; let νa := ν p (σ p a)
        let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
        ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) *
        (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
          s < elemIExt L_top (konnoLabel μ) p.succ b), ellipticTheta τ (zExt ν u σ p.succ b - νa)) *
        (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
            elemIExt L_top (konnoLabel μ) p.succ b < s),
          ellipticTheta τ (zExt ν u σ p.succ b - νa + γ))) *
      (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
        (ν p (σ p a) - ν p (σ p b) - γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1)

theorem konnoWNorm_def (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) :
    konnoWNorm τ γ μ ν u P =
      (-1 : ℂ) ^ (∑ p : Fin (m + 1), konnoK μ p * kExt (konnoK μ) L_top p.succ) *
        ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
          (∏ a : Fin (konnoK μ p),
            let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
            let C := konnoC μ c p.succ s; let νa := ν p (σ p a)
            let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
            ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) *
            (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
                s < elemIExt L_top (konnoLabel μ) p.succ b),
              ellipticTheta τ (zExt ν u σ p.succ b - νa)) *
            (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
                elemIExt L_top (konnoLabel μ) p.succ b < s),
              ellipticTheta τ (zExt ν u σ p.succ b - νa + γ))) *
          (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
            (ν p (σ p a) - ν p (σ p b) - γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1) :=
  by rfl

/-- Reversed/rescaled form of Konno's normalized elliptic weight function (Section 4, lines
1867--1896). -/
noncomputable def konnoWNormRev (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) : ℂ :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
    (∏ a : Fin (konnoK μ p),
      let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s; let νa := ν p (σ p a)
      let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
      let sumSelf := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = c).card
      let sumNext := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = p.succ).card
      (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
          elemIExt L_top (konnoLabel μ) p.succ b < s), ellipticTheta τ (νa - zExt ν u σ p.succ b)) *
      ellipticTheta τ (νa - νb + P p.succ - P c + γ * ((sumSelf : ℤ) - 1) - γ * (sumNext : ℤ)) *
      (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
          s < elemIExt L_top (konnoLabel μ) p.succ b),
        ellipticTheta τ (νa - zExt ν u σ p.succ b - γ))) *
    (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
      (ν p (σ p a) - ν p (σ p b) + γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1)

theorem konnoWNormRev_def (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) :
    konnoWNormRev τ γ μ ν u P =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p)), ∏ p : Fin (m + 1),
        (∏ a : Fin (konnoK μ p),
          let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s; let νa := ν p (σ p a)
          let νb := oneIdxVal (zExt ν u σ p.succ) (posExt L_top (konnoLabel μ) p a)
          let sumSelf := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = c).card
          let sumNext := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = p.succ).card
          (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
              elemIExt L_top (konnoLabel μ) p.succ b < s),
            ellipticTheta τ (νa - zExt ν u σ p.succ b)) *
          ellipticTheta τ (νa - νb + P p.succ - P c + γ * ((sumSelf : ℤ) - 1) - γ * (sumNext : ℤ)) *
          (∏ b ∈ Finset.univ.filter (fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
              s < elemIExt L_top (konnoLabel μ) p.succ b),
            ellipticTheta τ (νa - zExt ν u σ p.succ b - γ))) *
        (∏ a : Fin (konnoK μ p), ∏ b : Fin (konnoK μ p), if a < b then ellipticTheta τ
          (ν p (σ p a) - ν p (σ p b) + γ) / ellipticTheta τ (ν p (σ p a) - ν p (σ p b)) else 1) :=
  by rfl

private theorem naiveColorOfVec_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) {s : ℕ}
    (hs : 1 ≤ s ∧ s ≤ L_top) :
    naiveColorOfVec (μ ∘ Fin.rev) (L_top + 1 - s) = naiveColorOfVec μ s := by
  rw [naiveColorOfVec_def, naiveColorOfVec_def, oneIdxVal_of_mem _ ⟨by omega, by omega⟩,
    oneIdxVal_of_mem _ hs, Function.comp_apply,
    show (⟨L_top + 1 - s - 1, by omega⟩ : Fin L_top).rev = ⟨s - 1, by omega⟩ by
      ext; simp [Fin.rev]; omega]

private theorem konnoLabel_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (p : Fin (m + 1)) :
    konnoLabel (μ ∘ Fin.rev) p = (konnoLabel μ p).image (fun r ↦ L_top + 1 - r) := by
  ext r; simp only [konnoLabel_def, mem_fodaManabeSet_iff, hatI_zero_offsets, Finset.mem_Icc,
    Finset.mem_image]; constructor
  · rintro ⟨⟨h1, h2⟩, hcol⟩; refine ⟨L_top + 1 - r, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hrev := naiveColorOfVec_rev μ (s := L_top + 1 - r) ⟨by omega, by omega⟩
    rw [show L_top + 1 - (L_top + 1 - r) = r by omega] at hrev; rwa [← hrev]
  · rintro ⟨s, ⟨⟨h1, h2⟩, hcol⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, (naiveColorOfVec_rev μ ⟨h1, h2⟩).symm ▸ hcol⟩

/-- Reversing the naive coloring `μ ∘ Fin.rev` preserves all layer multiplicities `konnoK`. -/
theorem konnoK_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (p : Fin (m + 1)) :
    konnoK (μ ∘ Fin.rev) p = konnoK μ p := by
  rw [konnoK_def, konnoK_def, konnoLabel_rev, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, konnoLabel_def, mem_fodaManabeSet_iff,
    hatI_zero_offsets (L_top := L_top) p, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega

private theorem elemI_konnoLabel_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (p : Fin (m + 1)) (a : Fin (konnoK (μ ∘ Fin.rev) p)) : elemI (konnoLabel (μ ∘ Fin.rev)) p a =
      L_top + 1 - elemI (konnoLabel μ) p (Fin.cast (konnoK_rev μ p) a).rev := by
  have hI := isFodaManabeLabel_konnoLabel μ; have hI' := isFodaManabeLabel_konnoLabel (μ ∘ Fin.rev)
  rw [elemI_eq_orderEmbOfFin hI']
  let f : Fin (konnoK (μ ∘ Fin.rev) p) ↪o ℕ := OrderEmbedding.ofStrictMono
    (fun i ↦ L_top + 1 - elemI (konnoLabel μ) p (Fin.cast (konnoK_rev μ p) i).rev)
    fun i j hij ↦ by
      have hlt : Fin.cast (konnoK_rev μ p) i < Fin.cast (konnoK_rev μ p) j :=
        Fin.lt_def.mpr (Fin.lt_def.mp hij)
      have hle := elemI_strictMono hI p (Fin.rev_lt_rev.mpr hlt)
      have hm := hI.subset_hatI p (elemI_mem hI p (Fin.cast (konnoK_rev μ p) i).rev)
      rw [hatI_zero_offsets (L_top := L_top) p, Finset.mem_Icc] at hm; dsimp only; omega
  exact (congrFun (Finset.orderEmbOfFin_unique (hI'.card_eq p) (fun i ↦ by
    rw [konnoLabel_rev]; exact Finset.mem_image_of_mem _ (elemI_mem hI p _)) f.strictMono) a).symm

private theorem elemIExt_konnoLabel_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (p : Fin (m + 2)) (hkExt : kExt (konnoK (μ ∘ Fin.rev)) L_top p = kExt (konnoK μ) L_top p)
    (b : Fin (kExt (konnoK (μ ∘ Fin.rev)) L_top p)) :
    elemIExt L_top (konnoLabel (μ ∘ Fin.rev)) p b =
      L_top + 1 - elemIExt L_top (konnoLabel μ) p (Fin.cast hkExt b).rev := by
  revert hkExt b; refine Fin.lastCases (fun hkExt b ↦ ?_) (fun q hkExt b ↦ ?_) p
  · have hb : b.1 < L_top := by simpa [kExt_last] using b.isLt
    rw [elemIExt_last, elemIExt_last]; simp; omega
  · simp only [elemIExt_castSucc]; rw [elemI_konnoLabel_rev]; congr 2; ext; simp

private theorem konno_vand_rev (τ γ : ℂ) {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₁ → ℂ)
    (y : Fin n₂ → ℂ) (hxy : ∀ a, x a = y (Fin.cast h a).rev) :
    vandProd τ (-γ) x = vandProd τ γ y := by
  subst h
  have h1 : vandProd τ (-γ) x = vandProd τ (-γ) (fun a ↦ y a.rev) := Finset.prod_congr rfl fun a _ ↦
    Finset.prod_congr rfl fun b _ ↦ by split_ifs <;> simp [hxy, sub_eq_add_neg]
  rw [h1, vandProd, vandProd, prod_lt_rev_eq]
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_; split_ifs
  · simp only [Fin.rev_rev]
    rw [show y b - y a + -γ = -(y a - y b + γ) by ring, show y b - y a = -(y a - y b) by ring,
      ellipticTheta_neg, ellipticTheta_neg, neg_div_neg_eq]
  · rfl

private theorem konno_prod_filter_neg (τ : ℂ) {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (p₁ : Fin n₁ → Prop) [DecidablePred p₁] (p₂ : Fin n₂ → Prop) [DecidablePred p₂]
    (hp : ∀ b, p₁ b ↔ p₂ (e b)) (f₁ : Fin n₁ → ℂ) (f₂ : Fin n₂ → ℂ) (hf : ∀ b, f₁ b = -f₂ (e b)) :
    (∏ b ∈ Finset.univ.filter p₁, ellipticTheta τ (f₁ b)) =
      (-1 : ℂ) ^ (Finset.univ.filter p₂).card *
        ∏ b ∈ Finset.univ.filter p₂, ellipticTheta τ (f₂ b) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun b _ ↦ e b)
    (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp b).mp (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun b' hb' ↦ ⟨e.symm b', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hp _).mpr (by simpa using (Finset.mem_filter.mp hb').2)⟩, by simp⟩)
    fun b _ ↦ by rw [hf b, ellipticTheta_neg, neg_one_mul]

private theorem card_rev_filter {L : ℕ} (P Q : Fin L → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ j : Fin L, P j ↔ Q j.rev) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun j _ ↦ j.rev)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ j).mp (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j hj ↦ ⟨j.rev, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hPQ j.rev).mpr (by simpa using (Finset.mem_filter.mp hj).2)⟩, by simp⟩)

private theorem konnoC_rev {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2)) (p : Fin (m + 1))
    (a' : Fin (konnoK μ p)) :
    let s := elemI (konnoLabel μ) p a'; let c := naiveColorOfVec μ s
    let s' := L_top + 1 - s; let μ' := μ ∘ Fin.rev; let c' := naiveColorOfVec μ' s'
    konnoC μ' c' p.succ s' =
      ((Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = c).card : ℤ) -
        ((Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = p.succ).card : ℤ) - 1 := by
  intro s c s' μ' c'; have hI := isFodaManabeLabel_konnoLabel μ
  have hs_mem : s ∈ Finset.Icc 1 L_top :=
    hatI_zero_offsets (L_top := L_top) p ▸ hI.subset_hatI p (elemI_mem hI p a')
  have hs_bds := Finset.mem_Icc.mp hs_mem; have hc' : c' = c := naiveColorOfVec_rev μ hs_bds
  have hne_col : c ≠ p.succ := by
    rw [show c = naiveColorOfVec μ s from rfl, ← colorOfLabel_konnoLabel μ hs_mem]
    exact colorOfLabel_elemI_ne_succ hI p a'
  have h1 := card_rev_filter (fun j : Fin L_top ↦ s' ≤ j.1 + 1 ∧ μ' j = c')
    (fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = c) fun j ↦ by
      have := j.isLt; simp only [s', μ', hc', Function.comp_apply, Fin.val_rev]; omega
  have h2 := card_rev_filter (fun j : Fin L_top ↦ s' < j.1 + 1 ∧ μ' j = p.succ)
    (fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = p.succ) fun j ↦ by
      have := j.isLt; have hrv := Fin.val_rev j; simp only [s', μ', Function.comp_apply, hrv]
      refine ⟨fun ⟨h, hm⟩ ↦ ⟨by omega, hm⟩, fun ⟨h, hm⟩ ↦ ⟨?_, hm⟩⟩
      have hne_j : j.rev.1 + 1 ≠ s := fun hjs ↦ hne_col (by
        have hidx : (⟨s - 1, by have := hs_bds.1; omega⟩ : Fin L_top) = j.rev :=
          Fin.ext (show (s - 1 : ℕ) = j.rev.1 by have := hs_bds.1; omega)
        rw [show c = naiveColorOfVec μ s from rfl, naiveColorOfVec_def,
          oneIdxVal_of_mem _ hs_bds, hidx, hm])
      rw [hrv] at hne_j; omega
  rw [konnoC_def, h1, h2]

/-- Reversing `Fin L_top` and `Fin (konnoK μ p)` via `Fin.rev` transforms Konno's normalized
elliptic weight function `konnoWNorm` into `konnoWNormRev`, canceling the leading
`(-1)^{\sum k_p k_{p+1}}` factor and transforming `-[-(u-v)-γ]/[-(u-v)] = [u-v+γ]/[u-v]`. -/
theorem konnoWNorm_eq_konnoWNormRev (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) :
    konnoWNorm τ γ (μ ∘ Fin.rev) (fun p a ↦ ν p (Fin.cast (konnoK_rev μ p) a).rev) (u ∘ Fin.rev) P =
      konnoWNormRev τ γ μ ν u P := by
  let μ' := μ ∘ Fin.rev; let u' := u ∘ Fin.rev
  let ν' p (a : Fin (konnoK μ' p)) := ν p (Fin.cast (konnoK_rev μ p) a).rev
  let hk p : konnoK μ' p = konnoK μ p := konnoK_rev μ p
  let hkExt p : kExt (konnoK μ') L_top p = kExt (konnoK μ) L_top p :=
    Fin.lastCases (by simp [kExt_last]) (fun q ↦ by simp [kExt_castSucc, hk q]) p
  let permEquiv : ((p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ' p))) ≃
      ((p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p))) :=
    ⟨fun σ' p ↦ Equiv.permCongr Fin.revPerm (Equiv.permCongr (finCastEquiv (hk p)) (σ' p)),
     fun σ p ↦ Equiv.permCongr (finCastEquiv (hk p)).symm (Equiv.permCongr Fin.revPerm (σ p)),
     fun _ ↦ funext fun _ ↦ by ext _; simp [Equiv.permCongr_apply, finCastEquiv],
     fun _ ↦ funext fun _ ↦ by ext _; simp [Equiv.permCongr_apply, finCastEquiv]⟩
  have hν_eq : ∀ σ' p a, ν' p (σ' p a) = ν p (permEquiv σ' p (Fin.cast (hk p) a).rev) :=
    fun _ _ _ ↦ by simp [ν', permEquiv, Equiv.permCongr_apply, finCastEquiv]
  have hzExt_eq σ' p b : zExt ν' u' σ' p b = zExt ν u (permEquiv σ') p (Fin.cast (hkExt p) b).rev :=
    Fin.lastCases (fun b ↦ by simp [zExt_last, u', Fin.rev])
      (fun q b ↦ by simp only [zExt_castSucc, hν_eq]; congr 2; ext; simp [Fin.rev]) p b
  have hksum : (∑ p : Fin (m + 1), konnoK μ' p * kExt (konnoK μ') L_top p.succ) =
      ∑ p : Fin (m + 1), konnoK μ p * kExt (konnoK μ) L_top p.succ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hk p, hkExt p.succ]
  have hI := isFodaManabeLabel_konnoLabel μ; have hI' := isFodaManabeLabel_konnoLabel μ'
  rw [konnoWNorm_def, konnoWNormRev_def, hksum, ← Equiv.sum_comp permEquiv.symm, Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hlem (b : Fin (kExt (konnoK μ) L_top p.succ)) :
      elemIExt L_top (konnoLabel μ) p.succ b ≤ L_top := by
    revert b; refine Fin.lastCases (fun x ↦ ?_) (fun q x ↦ ?_) p.succ
    · have : x.1 < L_top := by simpa [kExt_last] using x.isLt
      rw [elemIExt_last]; omega
    · simp only [elemIExt_castSucc]; exact ((hatI_zero_offsets (L_top := L_top) q ▸
        Finset.mem_Icc).mp (hI.subset_hatI q (elemI_mem hI q _))).2
  have hσ' := permEquiv.apply_symm_apply σ; let σ' := permEquiv.symm σ
  let eA : Fin (konnoK μ' p) ≃ Fin (konnoK μ p) := (finCastEquiv (hk p)).trans Fin.revPerm
  have hνa a : ν' p (σ' p a) = ν p (σ p (eA a)) := by rw [hν_eq, hσ']; rfl
  dsimp only; rw [← mul_assoc]; refine congrArg₂ (· * ·) ?_ ?_
  · rw [show (-1 : ℂ) ^ (konnoK μ p * kExt (konnoK μ) L_top p.succ) =
      ∏ _ : Fin (konnoK μ' p), (-1 : ℂ) ^ kExt (konnoK μ) L_top p.succ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk p, ← pow_mul, mul_comm],
      ← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans (Equiv.prod_comp eA _)
    let a' := (Fin.cast (konnoK_rev μ p) a).rev; let s' := elemI (konnoLabel μ') p a
    let s := elemI (konnoLabel μ) p a'; let c' := naiveColorOfVec μ' s'
    let c := naiveColorOfVec μ s; let νa := ν' p (σ' p a)
    let z' := zExt ν' u' σ' p.succ; let z := zExt ν u σ p.succ
    have hz b : z' b = z (Fin.cast (hkExt p.succ) b).rev := by
      dsimp only [z', z]; rw [hzExt_eq, hσ']
    have hs_bds : 1 ≤ s ∧ s ≤ L_top := Finset.mem_Icc.mp
      (hatI_zero_offsets (L_top := L_top) p ▸ hI.subset_hatI p (elemI_mem hI p a'))
    have hs' : s' = L_top + 1 - s := elemI_konnoLabel_rev μ p a
    have hp1' := Finset.mem_Icc.mp (posExt_mem_Icc hI' p a)
    have hp1 := Finset.mem_Icc.mp (posExt_mem_Icc hI p a')
    let b₀' : Fin (kExt (konnoK μ') L_top p.succ) :=
      ⟨posExt L_top (konnoLabel μ') p a - 1, by omega⟩
    let b₀ : Fin (kExt (konnoK μ) L_top p.succ) := ⟨posExt L_top (konnoLabel μ) p a' - 1, by omega⟩
    have hb₀_rev : (Fin.cast (hkExt p.succ) b₀').rev = b₀ := by
      have h1 := elemIExt_konnoLabel_rev μ p.succ (hkExt p.succ) b₀'
      have hs'_unfold : elemI (konnoLabel μ') p a = L_top + 1 - elemI (konnoLabel μ) p a' := hs'
      rw [(elemIExt_eq_iff hI' p a b₀').mpr (by dsimp [b₀']; omega), hs'_unfold] at h1
      have h3 := hlem (Fin.cast (hkExt p.succ) b₀').rev
      have h4 := (elemIExt_eq_iff hI p a' (Fin.cast (hkExt p.succ) b₀').rev).mp (by omega)
      ext
      simp only [Fin.val_rev, Fin.val_cast, b₀, b₀'] at h4 ⊢
      omega
    have hνb : oneIdxVal z' (posExt L_top (konnoLabel μ') p a) =
        oneIdxVal z (posExt L_top (konnoLabel μ) p a') := by
      rw [oneIdxVal_of_mem _ hp1', oneIdxVal_of_mem _ hp1]; change z' b₀' = z b₀; rw [hz, hb₀_rev]
    let eB : Fin (kExt (konnoK μ') L_top p.succ) ≃ Fin (kExt (konnoK μ) L_top p.succ) :=
      ⟨fun b ↦ (Fin.cast (hkExt p.succ) b).rev, fun b ↦ Fin.cast (hkExt p.succ).symm b.rev,
        fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    have hrv b : elemIExt L_top (konnoLabel μ') p.succ b = L_top + 1 -
        elemIExt L_top (konnoLabel μ) p.succ (eB b) ∧
        elemIExt L_top (konnoLabel μ) p.succ (eB b) ≤ L_top :=
      ⟨elemIExt_konnoLabel_rev μ p.succ (hkExt p.succ) b, hlem (eB b)⟩
    have hprod1 := konno_prod_filter_neg τ eB (fun b ↦ s' < elemIExt L_top (konnoLabel μ') p.succ b)
      (fun b ↦ elemIExt L_top (konnoLabel μ) p.succ b < s)
      (fun b ↦ by obtain ⟨h1, h2⟩ := hrv b; dsimp [μ', eB] at *; rw [hs']; omega)
      (fun b ↦ z' b - νa) (fun b ↦ νa - z b) (fun b ↦ by dsimp [eB]; rw [hz]; ring)
    have hprod2 := konno_prod_filter_neg τ eB (fun b ↦ elemIExt L_top (konnoLabel μ') p.succ b < s')
      (fun b ↦ s < elemIExt L_top (konnoLabel μ) p.succ b)
      (fun b ↦ by obtain ⟨h1, h2⟩ := hrv b; dsimp [μ', eB] at *; rw [hs']; omega)
      (fun b ↦ z' b - νa + γ) (fun b ↦ νa - z b - γ) (fun b ↦ by dsimp [eB]; rw [hz]; ring)
    let sumSelf := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = c).card
    let sumNext := (Finset.univ.filter fun j : Fin L_top ↦ j.1 + 1 ≤ s ∧ μ j = p.succ).card
    have hc' : c' = c := by dsimp only [c', c]; rw [hs']; exact naiveColorOfVec_rev μ hs_bds
    have hC := konnoC_rev μ p a'; dsimp only at hC; rw [← hs'] at hC
    have hmid : ellipticTheta τ (oneIdxVal z' (posExt L_top (konnoLabel μ') p a) - νa +
          P c' - P p.succ - γ * (konnoC μ' c' p.succ s' : ℂ)) = (-1 : ℂ) * ellipticTheta τ
        (νa - oneIdxVal z (posExt L_top (konnoLabel μ) p a') + P p.succ - P c +
          γ * ((sumSelf : ℤ) - 1) - γ * (sumNext : ℤ)) := by
      dsimp only [μ', c', sumSelf, sumNext] at *
      rw [hνb, hC, hc', neg_one_mul, ← ellipticTheta_neg]; congr 1; push_cast; ring
    let F1 := Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
      elemIExt L_top (konnoLabel μ) p.succ b < s
    let F2 := Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
      s < elemIExt L_top (konnoLabel μ) p.succ b
    have hcard : 1 + F1.card + F2.card = kExt (konnoK μ) L_top p.succ := by
      dsimp only [F1, F2, s]; simp_rw [elemIExt_lt_iff hI p a', elemIExt_gt_iff hI p a']
      have hcs := card_split_pos b₀
      rwa [show b₀.1 + 1 = posExt L_top (konnoLabel μ) p a' from by dsimp [b₀]; omega] at hcs
    have hpow'' : (-1 : ℂ) ^ kExt (konnoK μ) L_top p.succ *
        ((-1 : ℂ) * ((-1 : ℂ) ^ F1.card * (-1 : ℂ) ^ F2.card)) = 1 := by
      rw [← pow_add, ← pow_succ', ← pow_add, show kExt (konnoK μ) L_top p.succ +
        (F1.card + F2.card + 1) = 2 * kExt (konnoK μ) L_top p.succ by omega,
        pow_mul, neg_one_sq, one_pow]
    have hreord (N M P1 P2 S1 S2 : ℂ) :
        N * ((-1 * M) * (S1 * P1) * (S2 * P2)) = (N * (-1 * (S1 * S2))) * (P1 * M * P2) := by ring
    have hνa' : νa = ν p (σ p (eA a)) := hνa a
    rw [hmid, hprod1, hprod2, hreord, hpow'', one_mul, hνa']; rfl
  · simpa [vandProd, sub_eq_add_neg] using konno_vand_rev τ γ (hk p)
      (fun a ↦ ν' p (σ' p a)) (fun a ↦ ν p (σ p a)) (fun a ↦ by rw [hν_eq, hσ'])

/-- Equivalence between `konnoWNormRev` and the normalized Foda--Manabe elliptic weight function
`psiEllNorm` at `I = konnoLabel μ` (Section 4, lines 1898--1940). -/
theorem konnoWNormRev_eq_psiEllNorm (τ γ : ℂ) {m L_top : ℕ} (μ : Fin L_top → Fin (m + 2))
    (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ) (u : Fin L_top → ℂ) (P : Fin (m + 2) → ℂ) :
    konnoWNormRev τ γ μ ν u P = psiEllNorm τ γ (konnoK μ) L_top ν u (konnoLabel μ) P := by
  have hI := isFodaManabeLabel_konnoLabel μ; rw [konnoWNormRev_def, psiEllNorm_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hs_mem : elemI (konnoLabel μ) p a ∈ Finset.Icc 1 L_top :=
    hatI_zero_offsets (L_top := L_top) p ▸ hI.subset_hatI p (elemI_mem hI p a)
  have hcc (l : Fin (m + 2)) : colorCount (0 : Fin m → ℕ) 0 L_top (colorOfLabel (0 : Fin m → ℕ) 0
        L_top (konnoLabel μ)) (Fin.last m) (elemI (konnoLabel μ) p a) l =
      (Finset.univ.filter fun j : Fin L_top ↦
        j.1 + 1 ≤ elemI (konnoLabel μ) p a ∧ μ j = l).card := by
    rw [colorCount_def, hatI_zero_offsets]
    refine Finset.card_bij (fun r hr ↦ ⟨r - 1, by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1; omega⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨by omega, by simpa [← colorOfLabel_konnoLabel_succ μ ⟨r - 1, by omega⟩,
          show r - 1 + 1 = r by omega] using hr.2.2⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
        have := congrArg Fin.val h; dsimp at this; omega)
      fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, j.2⟩,
          hj.1, (colorOfLabel_konnoLabel_succ μ j).trans hj.2⟩, by ext; simp⟩
  have hflt1 : (Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        elemIExt L_top (konnoLabel μ) p.succ b < elemI (konnoLabel μ) p a) =
      Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        b.1 + 1 < posExt L_top (konnoLabel μ) p a := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact elemIExt_lt_iff hI p a b
  have hflt2 : (Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        elemI (konnoLabel μ) p a < elemIExt L_top (konnoLabel μ) p.succ b) =
      Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        posExt L_top (konnoLabel μ) p a < b.1 + 1 := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact elemIExt_gt_iff hI p a b
  dsimp only; rw [hflt1, hflt2, colorOfLabel_konnoLabel μ hs_mem, hcc, hcc]
  congr 1; congr 1; congr 1; push_cast; ring

/-- Unnormalized-to-normalized identity for Konno's elliptic weight functions (Section 4, lines
1811--1816). -/
theorem konnoW_mul_denom_eq_konnoWNorm {τ γ : ℂ} (hτ : 0 < τ.im) {m L_top : ℕ}
    (μ : Fin L_top → Fin (m + 2)) (ν : (p : Fin (m + 1)) → Fin (konnoK μ p) → ℂ)
    (u : Fin L_top → ℂ) {P : Fin (m + 2) → ℂ} (hP : IsGenericDynParam τ γ P)
    (hν : ∀ (p : Fin (m + 1)) (a : Fin (konnoK μ p)) (b : Fin (kExt (konnoK μ) L_top p.succ)),
      zExt ν u (fun _ ↦ 1) p.succ b - ν p a + γ ∉ EllipticGamma.periodLattice τ) :
    (-1 : ℂ) ^ (∑ p : Fin (m + 1), konnoK μ p * kExt (konnoK μ) L_top p.succ) *
      (∏ p : Fin (m + 1), ∏ a : Fin (konnoK μ p),
        let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
        ellipticTheta τ (P c - P p.succ - γ * (konnoC μ c p.succ s : ℂ))) *
      (∏ p : Fin (m + 1), ∏ a : Fin (konnoK μ p), ∏ b : Fin (kExt (konnoK μ) L_top p.succ),
        ellipticTheta τ (zExt ν u (fun _ ↦ 1) p.succ b - ν p a + γ)) * konnoW τ γ μ ν u P =
      ellipticTheta τ γ ^ (∑ p : Fin (m + 1), konnoK μ p) * konnoWNorm τ γ μ ν u P := by
  have hI := isFodaManabeLabel_konnoLabel μ
  have hspec (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (konnoK μ p))) (p : Fin (m + 1)) :
      (∏ a : Fin (konnoK μ p), ∏ b : Fin (kExt (konnoK μ) L_top p.succ),
        ellipticTheta τ (zExt ν u (fun _ ↦ 1) p.succ b - ν p a + γ)) =
      ∏ a : Fin (konnoK μ p), ∏ b : Fin (kExt (konnoK μ) L_top p.succ),
        ellipticTheta τ (zExt ν u σ p.succ b - ν p (σ p a) + γ) := by
    rw [← Equiv.prod_comp (σ p)]; refine Fin.lastCases (fun _ ↦ ?_) (fun q _ ↦ ?_) p (σ p)
    · exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ by
        rw [zExt_succ_last, zExt_succ_last]
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hq : kExt (konnoK μ) L_top q.castSucc.succ = konnoK μ q.succ :=
        kExt_castSucc (konnoK μ) L_top q.succ
      let e := Equiv.permCongr (finCastEquiv hq).symm (σ q.succ)
      rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun b _ ↦ by
        rw [zExt_succ_castSucc, zExt_succ_castSucc]; simp [e, Equiv.permCongr_apply, finCastEquiv]
  have hden_ne (p : Fin (m + 1)) (a : Fin (konnoK μ p)) :
      let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s
      ellipticTheta τ (P c - P p.succ - γ * (konnoC μ c p.succ s : ℂ)) ≠ 0 := by
    intro s c; have hs_mem : s ∈ Finset.Icc 1 L_top :=
      hatI_zero_offsets (L_top := L_top) p ▸ hI.subset_hatI p (elemI_mem hI p a)
    have hne : c ≠ p.succ := by
      rw [show c = naiveColorOfVec μ s from rfl, ← colorOfLabel_konnoLabel μ hs_mem]
      exact colorOfLabel_elemI_ne_succ hI p a
    simpa [sub_eq_add_neg, mul_neg] using dyn_theta_sub_ne_zero hτ hP hne (-konnoC μ c p.succ s)
  have hz_ne σ p a b : ellipticTheta τ (zExt ν u σ p.succ b - ν p (σ p a) + γ) ≠ 0 := by
    refine ellipticTheta_ne_zero_of_notMem hτ ?_; revert a b
    refine Fin.lastCases (fun a b ↦ ?_) (fun q a b ↦ ?_) p
    · have h := hν (Fin.last m) (σ (Fin.last m) a) b
      rwa [zExt_succ_last, ← zExt_succ_last ν u σ b] at h
    · have hq : kExt (konnoK μ) L_top q.castSucc.succ = konnoK μ q.succ :=
        kExt_castSucc (konnoK μ) L_top q.succ
      let b' : Fin (kExt (konnoK μ) L_top q.castSucc.succ) :=
        Fin.cast hq.symm (σ q.succ (Fin.cast hq b))
      have h := hν q.castSucc (σ q.castSucc a) b'
      rw [zExt_succ_castSucc] at h ⊢; simpa [b'] using h
  rw [konnoW_def, konnoWNorm_def, mul_left_comm (ellipticTheta τ γ ^ _),
    mul_assoc ((-1 : ℂ) ^ _), mul_assoc ((-1 : ℂ) ^ _)]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hθpow : ellipticTheta τ γ ^ (∑ p : Fin (m + 1), konnoK μ p) =
      ∏ p : Fin (m + 1), ∏ _ : Fin (konnoK μ p), ellipticTheta τ γ := by
    simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [hθpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [hspec σ p]; dsimp only
  rw [← mul_assoc _ _ (∏ a, ∏ b, if a < b then _ else 1), ← mul_assoc (∏ _, ellipticTheta τ γ)]
  congr 1; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  let s := elemI (konnoLabel μ) p a; let c := naiveColorOfVec μ s; let C := konnoC μ c p.succ s
  let νa := ν p (σ p a); let z_next := zExt ν u σ p.succ
  let νb := oneIdxVal z_next (posExt L_top (konnoLabel μ) p a)
  have hb₀_mem := Finset.mem_Icc.mp (posExt_mem_Icc hI p a)
  let b₀ : Fin (kExt (konnoK μ) L_top p.succ) := ⟨posExt L_top (konnoLabel μ) p a - 1, by omega⟩
  let Fgt := Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
    s < elemIExt L_top (konnoLabel μ) p.succ b
  have hlt_eq : (Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        b.1 + 1 < b₀.1 + 1) =
      Finset.univ.filter fun b ↦ elemIExt L_top (konnoLabel μ) p.succ b < s := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, b₀, s, elemIExt_lt_iff hI p a b]
    omega
  have hgt_eq : (Finset.univ.filter fun b : Fin (kExt (konnoK μ) L_top p.succ) ↦
        b₀.1 + 1 < b.1 + 1) = Fgt := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, b₀, Fgt, s, elemIExt_gt_iff hI p a b]
    omega
  have hb₀_val : z_next b₀ = νb := (oneIdxVal_of_mem _ hb₀_mem).symm
  rw [← prod_split_pos b₀ (fun b ↦ ellipticTheta τ (z_next b - νa + γ)), hlt_eq, hgt_eq, hb₀_val]
  have hprod_cancel : (∏ b ∈ Fgt, ellipticTheta τ (z_next b - νa + γ)) *
      (∏ b ∈ Fgt, ellipticTheta τ (z_next b - νa) / ellipticTheta τ (z_next b - νa + γ)) =
      ∏ b ∈ Fgt, ellipticTheta τ (z_next b - νa) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ ↦ mul_div_cancel₀ _ (hz_ne σ p a b)
  have h1 : ellipticTheta τ (P c - P p.succ - γ * (C : ℂ)) ≠ 0 := hden_ne p a
  have h2 : ellipticTheta τ (νb - νa + γ) ≠ 0 := by rw [← hb₀_val]; exact hz_ne σ p a b₀
  have hmid : ellipticTheta τ (P c - P p.succ - γ * (C : ℂ)) * ellipticTheta τ (νb - νa + γ) *
      (ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) * ellipticTheta τ γ /
        (ellipticTheta τ (νb - νa + γ) * ellipticTheta τ (P c - P p.succ - γ * (C : ℂ)))) =
      ellipticTheta τ γ * ellipticTheta τ (νb - νa + P c - P p.succ - γ * (C : ℂ)) := by
    field_simp [h1, h2]
  have hring (d₁ d₂ p1 p2 m r : ℂ) :
      d₁ * (p1 * d₂ * p2) * (m * r) = (d₁ * d₂ * m) * (p2 * r) * p1 := by ring
  rw [hring, hmid, hprod_cancel]; ring

end KonnoWeight

/-! ### 4. Rimányi--Tarasov--Varchenko (RTV) multiplicative elliptic weight function -/

section RTVWeight

/-- Multiplicative normalization of the odd elliptic theta function (Section 4, lines
1981--1985): $\vartheta_{\mathrm{RTV}}(u \mid \tau) = e^{\pi i u}\,
\theta_{e^{2\pi i \tau}}(e^{-2\pi i u})$. -/
noncomputable def rtvTheta (τ u : ℂ) : ℂ :=
  cexp (π * Complex.I * u) *
    TauCeti.qTheta (cexp (2 * π * Complex.I * τ)) (cexp (-2 * π * Complex.I * u))

theorem rtvTheta_def (τ u : ℂ) : rtvTheta τ u = cexp (π * Complex.I * u) *
    TauCeti.qTheta (cexp (2 * π * Complex.I * τ)) (cexp (-2 * π * Complex.I * u)) := by rfl

/-- Rimányi--Tarasov--Varchenko multiplicative theta function $\vartheta(x)$ (Section 4, lines
1983--1984), parameterized by $q$, $x$, and a chosen square root $hx = x^{1/2}$. -/
noncomputable def rtvThetaMul (q x hx : ℂ) : ℂ :=
  (hx - hx⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1) * x)) * (∏' n : ℕ, (1 - q ^ (n + 1) * x⁻¹))

theorem rtvThetaMul_def (q x hx : ℂ) : rtvThetaMul q x hx = (hx - hx⁻¹) *
    (∏' n : ℕ, (1 - q ^ (n + 1) * x)) * (∏' n : ℕ, (1 - q ^ (n + 1) * x⁻¹)) := by rfl

/-- Multiplicative product expansion of `rtvTheta` for $\mathrm{Im}\,\tau > 0$ (Section 4, lines
1983--1984). -/
theorem rtvTheta_eq_rtvThetaMul {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) : rtvTheta τ u =
    rtvThetaMul (cexp (2 * π * Complex.I * τ)) (cexp (2 * π * Complex.I * u))
      (cexp (π * Complex.I * u)) := by
  have hq : ‖cexp (2 * π * Complex.I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff,
      show (2 * π * Complex.I * τ).re = -2 * π * τ.im by simp [Complex.mul_re]]
    nlinarith [Real.pi_pos]
  rw [rtvTheta_def, rtvThetaMul_def,
    TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (cexp (-2 * π * Complex.I * u)), ← mul_assoc,
    show cexp (π * Complex.I * u) * (1 - cexp (-2 * π * Complex.I * u)) =
      cexp (π * Complex.I * u) - (cexp (π * Complex.I * u))⁻¹ by
      simp only [mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_neg]; congr 2; ring,
    show cexp (-2 * π * Complex.I * u) = (cexp (2 * π * Complex.I * u))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring, inv_inv]; ring

@[simp, grind =] theorem rtvTheta_neg (τ u : ℂ) : rtvTheta τ (-u) = -rtvTheta τ u := by
  rw [rtvTheta_def, rtvTheta_def, TauCeti.qTheta_def, TauCeti.qTheta_def, ← mul_assoc, ← mul_assoc]
  have h1 : cexp (π * Complex.I * (-u)) * (1 - cexp (-2 * π * Complex.I * (-u))) =
      -(cexp (π * Complex.I * u) * (1 - cexp (-2 * π * Complex.I * u))) := by
    simp only [mul_sub, mul_one, ← Complex.exp_add]
    rw [show π * Complex.I * (-u) + -2 * π * Complex.I * (-u) = π * Complex.I * u by ring,
      show π * Complex.I * u + -2 * π * Complex.I * u = π * Complex.I * (-u) by ring]; ring
  have hprod : (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * τ) ^ (n + 1) *
          cexp (-2 * π * Complex.I * (-u))) *
        (1 - cexp (2 * π * Complex.I * τ) ^ (n + 1) * (cexp (-2 * π * Complex.I * (-u)))⁻¹)) =
      ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * τ) ^ (n + 1) * cexp (-2 * π * Complex.I * u)) *
        (1 - cexp (2 * π * Complex.I * τ) ^ (n + 1) * (cexp (-2 * π * Complex.I * u))⁻¹) := by
    congr 1; ext n; rw [show cexp (-2 * π * Complex.I * (-u)) = (cexp (-2 * π * Complex.I * u))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring, inv_inv, mul_comm]
  rw [h1, neg_mul, hprod]

/-- Rimányi--Tarasov--Varchenko counting function $p_{I, j}(m) = |I_j \cap \{1, \dots, m - 1\}|$
(Section 4, line 1989). -/
def rtvP {m : ℕ} (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) (j : Fin (m + 2)) (r : ℕ) : ℕ :=
  ((Finset.Icc 1 L_top).filter fun s ↦ s < r ∧ colorOfLabel (0 : Fin m → ℕ) 0 L_top I s = j).card

theorem rtvP_def {m : ℕ} (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) (j : Fin (m + 2)) (r : ℕ) :
    rtvP L_top I j r = ((Finset.Icc 1 L_top).filter fun s ↦
      s < r ∧ colorOfLabel (0 : Fin m → ℕ) 0 L_top I s = j).card := by rfl

/-- Relating RTV's $p_{I, j}(I_a^{(p)}) - p_{I, p+1}(I_a^{(p)})$ to the dynamical counting
symbols $C^{(M)}(I_a^{(p)}, i_{I_a^{(p)}}) - C^{(M)}(I_a^{(p)}, p + 1) - 1$ (Section 4, lines
2011--2013). -/
theorem rtvP_sub_eq_colorCount {m : ℕ} {k : Fin (m + 1) → ℕ} {L_top : ℕ}
    {I : Fin (m + 1) → Finset ℕ} (hI : IsFodaManabeLabel k 0 0 L_top I) (p : Fin (m + 1))
    (a : Fin (k p)) :
    let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I; let r := elemI I p a
    (rtvP L_top I (col r) r : ℤ) - (rtvP L_top I p.succ r : ℤ) =
      (colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) r (col r) : ℤ) -
        (colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) r p.succ : ℤ) - 1 := by
  intro col r; have hr_mem : r ∈ Finset.Icc 1 L_top :=
    hatI_zero_offsets (L_top := L_top) p ▸ hI.subset_hatI p (elemI_mem hI p a)
  have h1 : colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) r (col r) =
      rtvP L_top I (col r) r + 1 := by
    rw [colorCount_def, rtvP_def, hatI_zero_offsets]
    have hins : ((Finset.Icc 1 L_top).filter fun s ↦ s ≤ r ∧ col s = col r) =
        insert r ((Finset.Icc 1 L_top).filter fun s ↦ s < r ∧ col s = col r) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
      · rintro ⟨hs, hle, hcol⟩; rcases lt_or_eq_of_le hle with hlt | rfl
        exacts [Or.inr ⟨hs, hlt, hcol⟩, Or.inl rfl]
      · rintro (rfl | ⟨hs, hlt, hcol⟩); exacts [⟨hr_mem, le_rfl, rfl⟩, ⟨hs, hlt.le, hcol⟩]
    rw [hins, Finset.card_insert_of_notMem (fun h ↦ by have := (Finset.mem_filter.mp h).2.1; omega)]
  have h2 : colorCount (0 : Fin m → ℕ) 0 L_top col (Fin.last m) r p.succ =
      rtvP L_top I p.succ r := by
    rw [colorCount_def, rtvP_def, hatI_zero_offsets]
    have hne : col r ≠ p.succ := colorOfLabel_elemI_ne_succ hI p a
    congr 1; ext s; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hs, hle, hcol⟩; exact ⟨hs, lt_of_le_of_ne hle (fun heq ↦ hne (heq ▸ hcol)), hcol⟩
    · rintro ⟨hs, hlt, hcol⟩; exact ⟨hs, hlt.le, hcol⟩
  rw [h1, h2]; push_cast; ring

/-- Piecewise multiplicative factor $\psi_{I, p, a, c}^{\mathrm{ell}}$ (Section 4,
eq. `\eqref{cases}`). -/
noncomputable def rtvPsiEll (τ γ : ℂ) {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) (p : Fin (m + 1)) (a : Fin (k p))
    (c : Fin (kExt k L_top p.succ)) (za zc : ℂ) : ℂ :=
  let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I; let q := cexp (2 * π * Complex.I * τ)
  let h := cexp (2 * π * Complex.I * γ); let hh := cexp (π * Complex.I * γ)
  let x0 := cexp (2 * π * Complex.I * za) / cexp (2 * π * Complex.I * zc)
  let hx0 := cexp (π * Complex.I * za) / cexp (π * Complex.I * zc)
  if elemIExt L_top I p.succ c < elemI I p a then rtvThetaMul q x0 hx0
  else if elemIExt L_top I p.succ c = elemI I p a then
    let j := col (elemI I p a)
    let d : ℤ := (rtvP L_top I j (elemI I p a) : ℤ) - (rtvP L_top I p.succ (elemI I p a) : ℤ)
    rtvThetaMul q
      (x0 * h ^ d * (cexp (2 * π * Complex.I * lam p.succ) / cexp (2 * π * Complex.I * lam j)))
      (hx0 * hh ^ d * (cexp (π * Complex.I * lam p.succ) / cexp (π * Complex.I * lam j)))
  else rtvThetaMul q (x0 * h⁻¹) (hx0 * hh⁻¹)

theorem rtvPsiEll_def (τ γ : ℂ) {m : ℕ} {k : Fin (m + 1) → ℕ} (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) (p : Fin (m + 1)) (a : Fin (k p))
    (c : Fin (kExt k L_top p.succ)) (za zc : ℂ) : rtvPsiEll τ γ L_top I lam p a c za zc =
      let col := colorOfLabel (0 : Fin m → ℕ) 0 L_top I; let q := cexp (2 * π * Complex.I * τ)
      let h := cexp (2 * π * Complex.I * γ); let hh := cexp (π * Complex.I * γ)
      let x0 := cexp (2 * π * Complex.I * za) / cexp (2 * π * Complex.I * zc)
      let hx0 := cexp (π * Complex.I * za) / cexp (π * Complex.I * zc)
      if elemIExt L_top I p.succ c < elemI I p a then rtvThetaMul q x0 hx0
      else if elemIExt L_top I p.succ c = elemI I p a then
        let j := col (elemI I p a)
        let d : ℤ := (rtvP L_top I j (elemI I p a) : ℤ) - (rtvP L_top I p.succ (elemI I p a) : ℤ)
        rtvThetaMul q
          (x0 * h ^ d * (cexp (2 * π * Complex.I * lam p.succ) / cexp (2 * π * Complex.I * lam j)))
          (hx0 * hh ^ d * (cexp (π * Complex.I * lam p.succ) / cexp (π * Complex.I * lam j)))
      else rtvThetaMul q (x0 * h⁻¹) (hx0 * hh⁻¹) := by rfl

/-- Rimányi--Tarasov--Varchenko multiplicative elliptic weight function $W_I^{\mathrm{ell,norm}}$
(Section 4, eqs. `\eqref{RTVellipticweightfunctions}`--`\eqref{cases}`), evaluated at
$q = e^{2\pi i \tau}$, $t_a^{(p)} = e^{2\pi i z_a^{(p)}}$, $t_c^{(M+1)} = e^{2\pi i w_c}$,
$h = e^{2\pi i \gamma}$, and $\mu_j = e^{2\pi i \lambda_j}$. -/
noncomputable def rtvW_ellNorm (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let q := cexp (2 * π * Complex.I * τ)
  let h := cexp (2 * π * Complex.I * γ); let hh := cexp (π * Complex.I * γ)
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)), ∏ p : Fin (m + 1),
    (∏ a : Fin (k p), ∏ c : Fin (kExt k L_top p.succ),
      rtvPsiEll τ γ L_top I lam p a c (z p (σ p a)) (zExt z w_top σ p.succ c)) *
    (∏ a : Fin (k p), ∏ b : Fin (k p), if a < b then
      let za := z p (σ p a); let zb := z p (σ p b)
      rtvThetaMul q (h * cexp (2 * π * Complex.I * za) / cexp (2 * π * Complex.I * zb))
        (hh * cexp (π * Complex.I * za) / cexp (π * Complex.I * zb)) /
        rtvThetaMul q (cexp (2 * π * Complex.I * zb) / cexp (2 * π * Complex.I * za))
          (cexp (π * Complex.I * zb) / cexp (π * Complex.I * za)) else 1)

theorem rtvW_ellNorm_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : rtvW_ellNorm τ γ k L_top z w_top I lam =
      let q := cexp (2 * π * Complex.I * τ)
      let h := cexp (2 * π * Complex.I * γ); let hh := cexp (π * Complex.I * γ)
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)), ∏ p : Fin (m + 1),
        (∏ a : Fin (k p), ∏ c : Fin (kExt k L_top p.succ),
          rtvPsiEll τ γ L_top I lam p a c (z p (σ p a)) (zExt z w_top σ p.succ c)) *
        (∏ a : Fin (k p), ∏ b : Fin (k p), if a < b then
          let za := z p (σ p a); let zb := z p (σ p b)
          rtvThetaMul q (h * cexp (2 * π * Complex.I * za) / cexp (2 * π * Complex.I * zb))
            (hh * cexp (π * Complex.I * za) / cexp (π * Complex.I * zb)) /
            rtvThetaMul q (cexp (2 * π * Complex.I * zb) / cexp (2 * π * Complex.I * za))
              (cexp (π * Complex.I * zb) / cexp (π * Complex.I * za)) else 1) := by rfl

private theorem theta_eq_mul_rtvThetaMul {τ : ℂ} (hτ : 0 < τ.im) (c u : ℂ)
    (hθ : ∀ w, ellipticTheta τ w = c * rtvTheta τ w) {x hx : ℂ}
    (hx1 : cexp (2 * π * Complex.I * u) = x) (hx2 : cexp (π * Complex.I * u) = hx) :
    ellipticTheta τ u = c * rtvThetaMul (cexp (2 * π * Complex.I * τ)) x hx := by
  rw [hθ, rtvTheta_eq_rtvThetaMul hτ, hx1, hx2]

/-- Equivalence between `psiEllNorm` and the Rimányi--Tarasov--Varchenko multiplicative
elliptic weight function `rtvW_ellNorm` up to a nonzero theta-normalization power (with `c ≠ 0`
depending only on `τ`) and sign factor (Section 4, lines 1946--2014). -/
theorem psiEllNorm_eq_mul_rtvW_ellNorm {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ (γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_top : ℕ)
        (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_top : Fin L_top → ℂ)
        (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
        IsFodaManabeLabel k 0 0 L_top I →
          psiEllNorm τ γ k L_top z w_top I lam =
            (-1 : ℂ) ^ (∑ p : Fin (m + 1), Nat.choose (k p) 2) *
              c ^ (∑ p : Fin (m + 1), k p * kExt k L_top p.succ) *
              rtvW_ellNorm τ γ k L_top z w_top I lam := by
  obtain ⟨c, hc, hrel⟩ := EllipticGamma.exists_ne_zero_jacobiOddSeries_eq_mul_qTheta hτ
  refine ⟨c, hc, fun γ {m} k L_top z w_top I lam hI ↦ ?_⟩
  have hθ w : ellipticTheta τ w = c * rtvTheta τ w := by
    rw [ellipticTheta_def, rtvTheta_def, hrel w, mul_assoc]
  rw [psiEllNorm_def, rtvW_ellNorm_def]; dsimp only
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_comm ((-1 : ℂ) ^ Nat.choose (k p) 2), mul_mul_mul_comm (c ^ _)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [show c ^ (k p * kExt k L_top p.succ) = ∏ _ : Fin (k p), c ^ kExt k L_top p.succ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    let za := z p (σ p a); let z_next := zExt z w_top σ p.succ
    have hp_mem := Finset.mem_Icc.mp (posExt_mem_Icc hI p a)
    let c₀ : Fin (kExt k L_top p.succ) := ⟨posExt L_top I p a - 1, by omega⟩
    have hc₀_pos : c₀.1 + 1 = posExt L_top I p a := by dsimp [c₀]; omega
    rw [show c ^ kExt k L_top p.succ = ∏ _ : Fin (kExt k L_top p.succ), c by simp,
      ← Finset.prod_mul_distrib, ← prod_split_pos c₀]
    have hleft : (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦
          i.1 + 1 < posExt L_top I p a), ellipticTheta τ (za - z_next i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ i.1 + 1 < c₀.1 + 1),
          c * rtvPsiEll τ γ L_top I lam p a i za (z_next i) := by
      simp_rw [← hc₀_pos]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hlt := (elemIExt_lt_iff hI p a i).mpr (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [rtvPsiEll_def]; dsimp only; simp only [hlt, ↓reduceIte]
      refine theta_eq_mul_rtvThetaMul hτ c _ hθ ?_ ?_ <;>
        rw [← Complex.exp_sub] <;> congr 1 <;> ring
    have hright : (∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦
          posExt L_top I p a < i.1 + 1), ellipticTheta τ (za - z_next i - γ)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (kExt k L_top p.succ) ↦ c₀.1 + 1 < i.1 + 1),
          c * rtvPsiEll τ γ L_top I lam p a i za (z_next i) := by
      simp_rw [← hc₀_pos]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hgt := (elemIExt_gt_iff hI p a i).mpr (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [rtvPsiEll_def]; dsimp only; simp only [not_lt_of_gt hgt, hgt.ne', ↓reduceIte]
      refine theta_eq_mul_rtvThetaMul hτ c _ hθ ?_ ?_ <;>
        rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add] <;> congr 1 <;> ring
    have hmid : ellipticTheta τ (za - oneIdxVal z_next (posExt L_top I p a) + lam p.succ -
          lam (colorOfLabel 0 0 L_top I (elemI I p a)) +
        γ * ((colorCount 0 0 L_top (colorOfLabel 0 0 L_top I) (Fin.last m) (elemI I p a)
            (colorOfLabel 0 0 L_top I (elemI I p a)) : ℤ) -
          (colorCount 0 0 L_top (colorOfLabel 0 0 L_top I) (Fin.last m) (elemI I p a) p.succ : ℤ) -
          1)) = c * rtvPsiEll τ γ L_top I lam p a c₀ za (z_next c₀) := by
      have heq := (elemIExt_eq_iff hI p a c₀).mpr hc₀_pos
      have hPc : ((colorCount 0 0 L_top (colorOfLabel 0 0 L_top I) (Fin.last m) (elemI I p a)
            (colorOfLabel 0 0 L_top I (elemI I p a)) : ℤ) : ℂ) - ((colorCount 0 0 L_top
            (colorOfLabel 0 0 L_top I) (Fin.last m) (elemI I p a) p.succ : ℤ) : ℂ) - 1 =
          (((rtvP L_top I (colorOfLabel 0 0 L_top I (elemI I p a)) (elemI I p a) : ℤ) -
            (rtvP L_top I p.succ (elemI I p a) : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (rtvP_sub_eq_colorCount hI p a).symm
      rw [oneIdxVal_of_mem _ hp_mem, hPc, rtvPsiEll_def]; dsimp only
      simp only [heq, lt_irrefl, ↓reduceIte]
      refine theta_eq_mul_rtvThetaMul hτ c _ hθ ?_ ?_ <;>
        rw [← cexp_mul_int, ← Complex.exp_sub, ← Complex.exp_sub, ← Complex.exp_add,
          ← Complex.exp_add] <;> congr 1 <;> ring
    rw [hleft, hmid, hright]
  · rw [← prod_ite_lt_neg_one (k p), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_; by_cases hab : a < b
    · simp only [hab, ↓reduceIte]; let za := z p (σ p a); let zb := z p (σ p b)
      have hnum : ellipticTheta τ (za - zb + γ) = c * rtvThetaMul (cexp (2 * π * Complex.I * τ))
          (cexp (2 * π * Complex.I * γ) * cexp (2 * π * Complex.I * za) /
            cexp (2 * π * Complex.I * zb))
          (cexp (π * Complex.I * γ) * cexp (π * Complex.I * za) / cexp (π * Complex.I * zb)) := by
        refine theta_eq_mul_rtvThetaMul hτ c _ hθ ?_ ?_ <;>
          rw [← Complex.exp_add, ← Complex.exp_sub] <;> congr 1 <;> ring
      have hden : ellipticTheta τ (za - zb) = -(c * rtvThetaMul (cexp (2 * π * Complex.I * τ))
          (cexp (2 * π * Complex.I * zb) / cexp (2 * π * Complex.I * za))
          (cexp (π * Complex.I * zb) / cexp (π * Complex.I * za))) := by
        rw [show za - zb = -(zb - za) by ring, ellipticTheta_neg]; congr 1
        refine theta_eq_mul_rtvThetaMul hτ c _ hθ ?_ ?_ <;>
          rw [← Complex.exp_sub] <;> congr 1 <;> ring
      rw [hnum, hden]
      dsimp only [za, zb]
      by_cases h0 : rtvThetaMul (cexp (2 * π * Complex.I * τ))
          (cexp (2 * π * Complex.I * z p (σ p b)) / cexp (2 * π * Complex.I * z p (σ p a)))
          (cexp (π * Complex.I * z p (σ p b)) / cexp (π * Complex.I * z p (σ p a))) = 0
      · simp [h0]
      · field_simp [hc, h0]
    · simp [hab]

end RTVWeight

end Papers.arxiv_2412_13561
