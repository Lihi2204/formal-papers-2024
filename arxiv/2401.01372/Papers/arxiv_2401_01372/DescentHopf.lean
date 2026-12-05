module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenLocalityHopf
public import Papers.arxiv_2401_01372.DescentMap
public import PaperLib.Algebra.HopfAlgebra.Antipode
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The Descent Hopf Algebra on $\mathcal{H}_{\mathbb{Z}_{\ge 1}}$ and Coproduct Identification

This module formalizes Subsections 4.2 and 4.3 together with Theorem 2.5(ii) from Li Guo,
Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle algebra and fractions
from multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms:

1. **Variable-relabelling equivariance and variable-independence (`lem:nodependchoice`)**:
   `ChenIdx.relabel`, `chenRelabel`, `chenCoprod_comp_chenRelabel`, and
   `piTensor_chenCoprod_indep_vars`.
2. **Descended coproduct and Hopf algebra (`eq:descop`, `eq:pidelta`, `lem:only 1`, `t:deschopf`)**:
   `descCoprod`, `descCoprod_mzvVec`, `descCoprod_comp_pi`, `piHom_lmulTensor`,
   `piTensor_chenCoprod_lmul_eq_descCoprod_mul`, `instCoalgebraMzvShuffleAlgebra`,
   `instBialgebraMzvShuffleAlgebra`, `instIsConnectedGradedMzvWeight`,
   `instHopfAlgebraMzvShuffleAlgebra`, and `desc_hopf_algebra_theorem`.
3. **Derivation-to-coderivation correspondence (`lem:partialanddelta`,
   `lem:tensorpartialanddelta`, `lem:deltacommuteDeltage1`)**:
   `piHom_chenPartial_one`, `piHom_chenPartial_ofLists_le`, `piHom_chenPartial_ofLists_gt`,
   `piHom_chenPartial_emb`, Erratum #3 counterexample
   `lem_tensorpartialanddelta_literal_first_eq_ne`, the repaired three-equation Lemma 4.10
   (`lem_tensorpartialanddelta`), and `descCoprod_comp_mzvDelta`.
4. **Coproduct coincidence and Theorem 2.5(ii) (`p:copcompatible`, `thm:shuhopf` `(i:shuhopf2)`)**:
   `descCoprod_eq_recCoprod`, non-instance connected graded Hopf algebra structures
   `recCoalgebraMzvShuffleAlgebra`, `recBialgebraMzvShuffleAlgebra`,
   `recIsConnectedGradedMzvShuffleAlgebra`, `recHopfAlgebraMzvShuffleAlgebra`, and
   `mzvShuffle_recCoprod_hopf_theorem`.

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 4.2 (`L1241–1335`):
  - Relabelling equivariance (`L1241–1244`): `ChenIdx.relabel`, `chenRelabel`,
    `chenCoprod_comp_chenRelabel`, `chenCoprod_chenFrac_relabel_ofLists`.
  - Lemma `lem:nodependchoice` (`L1245–1248`): `piTensor_chenCoprod_indep_vars`.
  - Equations `eq:descop`, `eq:pidelta`, diagram `L1266–1269`: `descCoprod`, `descCoprod_one`,
    `descCoprod_mzvVec`, `descCoprod_comp_pi`, `piHom_lmulTensor`.
  - Lemma `lem:only 1` (`L1272–1279`): `piTensor_chenCoprod_lmul_eq_descCoprod_mul`.
  - Theorem `t:deschopf` (`L1281–1335`): `descCoprod_coassoc`,
    `rTensor_mzvCounit_comp_descCoprod`, `lTensor_mzvCounit_comp_descCoprod`, `descCoprod_mul`,
    `instCoalgebraMzvShuffleAlgebra`, `instBialgebraMzvShuffleAlgebra`,
    `instIsConnectedGradedMzvWeight`, `instHopfAlgebraMzvShuffleAlgebra`,
    `desc_hopf_algebra_theorem`.
- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 4.3 (`L1337–1466`) and Section 2 (`L735–736`):
  - Lemma `lem:partialanddelta` (`L1341–1373`): `piHom_chenPartial_one`,
    `piHom_chenPartial_ofLists_le`, `piHom_chenPartial_ofLists_gt`, `piHom_chenPartial_emb`.
  - Lemma `lem:tensorpartialanddelta` (`L1375–1426`):
    `lem_tensorpartialanddelta_literal_first_eq_ne`, `lem_tensorpartialanddelta`.
  - Lemma `lem:deltacommuteDeltage1` (`L1428–1456`): `descCoprod_comp_mzvDelta`,
    `descCoprod_mzvDelta_apply`.
  - Proposition `p:copcompatible` (`L1459–1466`) and Theorem `thm:shuhopf` `(i:shuhopf2)`
    (`L735–736`): `descCoprod_replicate_one`, `descCoprod_eq_recCoprod`,
    `recCoalgebraMzvShuffleAlgebra`, `recBialgebraMzvShuffleAlgebra`,
    `recIsConnectedGradedMzvShuffleAlgebra`, `recHopfAlgebraMzvShuffleAlgebra`,
    `mzvShuffle_recCoprod_hopf_theorem`.

## Formalization Notes

- **Lemma 4.10 (`lem:tensorpartialanddelta`, `L1378–1379`)**: In the first displayed equality,
  the right tensor factor is printed with variables $x_{\ell_{k+1}}, \dots, x_{\ell_{k+m}}$
  while the left-hand partial derivative is $\partial_{\ell_i}$ and the right-hand operator is
  $(A \mathbin{\text{\textcircled{s}}} \delta_i)$. For $B = \mathrm{id}$, $A = \mathrm{id}$,
  $k = m = 1$, $s = [1]$, $t = [1]$, $\ell_1 = 1$, $\ell_2 = 2$, $i = 1$, the LHS evaluates to
  $0$ whereas the RHS equals $\mathbf{1} \otimes [2] \ne 0$
  (`lem_tensorpartialanddelta_literal_first_eq_ne`). Replacing the variable indices of the right
  factor in the first equality by $x_{\ell_1}, \dots, x_{\ell_m}$ restores validity
  (`lem_tensorpartialanddelta`).
-/

public section

namespace Papers.arxiv_2401_01372

open Locality
open scoped TensorProduct

/-! ### Part 1: Variable-Relabelling Equivariance and Lemma 4.6 (`lem:nodependchoice`) -/

private lemma chenFrac_unitOfVars_congr' {xs₁ xs₂ : List ℕ+}
    (h1 : xs₁.Nodup) (h2 : xs₂.Nodup) (h : xs₁ = xs₂) :
    chenFrac (ChenIdx.unitOfVars xs₁ h1) = chenFrac (ChenIdx.unitOfVars xs₂ h2) := by
  subst h; rfl

private lemma chenFrac_ofLists_congr {s₁ s₂ xs₁ xs₂ : List ℕ+}
    (h1 : s₁.length = xs₁.length) (hn1 : xs₁.Nodup)
    (h2 : s₂.length = xs₂.length) (hn2 : xs₂.Nodup)
    (hs : s₁ = s₂) (hxs : xs₁ = xs₂) :
    chenFrac (ChenIdx.ofLists s₁ xs₁ h1 hn1) = chenFrac (ChenIdx.ofLists s₂ xs₂ h2 hn2) := by
  subst hs hxs; rfl

private lemma chenIdx_unit_or_decExp (idx : ChenIdx) :
    idx = ChenIdx.unitOfVars (idx.entries.map Prod.snd) idx.nodup_vars ∨
      ∃ (idx' : ChenIdx) (r : Fin idx'.entries.length),
        idx'.weight < idx.weight ∧ idx = idx'.incExp r := by
  by_cases hunit : ∀ p ∈ idx.entries, p.1.val = 1
  · refine Or.inl (ChenIdx.ext (by
      rw [ChenIdx.unitOfVars_entries]
      refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
      simp only [List.getElem_zip, List.getElem_replicate, List.getElem_map]
      exact Prod.ext (PNat.eq (hunit _ (List.getElem_mem hk₁))) rfl))
  · push Not at hunit; rcases hunit with ⟨p, hp, hpne⟩
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hp
    have hm1 : 1 < (idx.entries[m]).1.val := by
      have := p.1.pos; rw [← hget] at this hpne; omega
    let entries' := idx.entries.set m
      (⟨(idx.entries[m]).1.val - 1, by omega⟩, (idx.entries[m]).2)
    have hnodup' : (entries'.map Prod.snd).Nodup := by
      have hmap : entries'.map Prod.snd = idx.entries.map Prod.snd := by
        rw [List.map_set, show (idx.entries[m]).2 = (idx.entries.map Prod.snd)[m]'(by simp [hm])
          from by simp, List.set_getElem_self]
      exact hmap ▸ idx.nodup_vars
    let idx' : ChenIdx := ⟨entries', hnodup'⟩
    let r : Fin idx'.entries.length := ⟨m, by simp [idx', entries', hm]⟩
    have hinc : idx = idx'.incExp r := by
      ext1; rw [ChenIdx.incExp_entries]
      refine List.ext_getElem (by simp [idx', entries']) fun k _ _ ↦ ?_
      by_cases hkm : k = m
      · subst hkm
        change idx.entries[k] = ((entries'.set k ((entries'[k]'(by simp [entries', hm])).1 + 1,
            (entries'[k]'(by simp [entries', hm])).2))[k]'(by simp [entries', hm]))
        rw [List.getElem_set_self]; dsimp only [entries']; rw [List.getElem_set_self]
        exact Prod.ext (PNat.eq (by rw [PNat.add_coe, PNat.val_ofNat]; dsimp; omega)) rfl
      · simp [idx', entries', r, List.getElem_set_ne (Ne.symm hkm)]
    exact Or.inr ⟨idx', r, by rw [hinc, ChenIdx.incExp_weight]; omega, hinc⟩

private lemma chenIdx_weight_rec' {P : ChenIdx → Prop}
    (hunit : ∀ (xs : List ℕ+) (h : xs.Nodup), P (ChenIdx.unitOfVars xs h))
    (hstep : ∀ (idx : ChenIdx) (r : Fin idx.entries.length), P idx → P (idx.incExp r))
    (idx : ChenIdx) : P idx := by
  induction hW : idx.weight using Nat.strong_induction_on generalizing idx with
  | ind W ih =>
    subst hW
    rcases chenIdx_unit_or_decExp idx with hu | ⟨i', r, hwt, hinc⟩
    · rw [hu]; exact hunit _ _
    · rw [hinc]; exact hstep i' r (ih i'.weight hwt i' rfl)

/-- Relabel all variable indices in a `ChenIdx` along an injective map `σ : ℕ+ ↪ ℕ+`. -/
def ChenIdx.relabel (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) : ChenIdx where
  entries := idx.entries.map (Prod.map id σ)
  nodup_vars := by
    have hmap : (idx.entries.map (Prod.map id σ)).map Prod.snd =
        (idx.entries.map Prod.snd).map σ := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact idx.nodup_vars.map σ.injective

@[simp]
theorem ChenIdx.relabel_entries (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) :
    (idx.relabel σ).entries = idx.entries.map (Prod.map id σ) := by
  unfold ChenIdx.relabel; rfl

@[simp]
theorem ChenIdx.relabel_empty (σ : ℕ+ ↪ ℕ+) : ChenIdx.empty.relabel σ = ChenIdx.empty := by
  ext1; rw [ChenIdx.relabel_entries]; rfl

theorem ChenIdx.relabel_entries_length (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) :
    (idx.relabel σ).entries.length = idx.entries.length := by
  simp

@[simp]
theorem ChenIdx.relabel_varFinset (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) :
    (idx.relabel σ).varFinset = idx.varFinset.map σ := by
  ext v
  simp only [ChenIdx.mem_varFinset_iff, ChenIdx.relabel_entries, List.map_map,
    Function.comp_def, Prod.map_snd, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

@[simp]
theorem ChenIdx.relabel_incExp (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) (r : Fin idx.entries.length) :
    (idx.incExp r).relabel σ = (idx.relabel σ).incExp ⟨r.val, by simp⟩ := by
  ext1
  simp [ChenIdx.relabel_entries, ChenIdx.incExp_entries, List.map_set]

theorem ChenIdx.relabel_ofLists (σ : ℕ+ ↪ ℕ+) (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) :
    (ChenIdx.ofLists s xs hlen hnodup).relabel σ =
      ChenIdx.ofLists s (xs.map σ) (by simp [hlen]) (hnodup.map σ.injective) := by
  ext1
  rw [ChenIdx.relabel_entries, ChenIdx.ofLists_entries, ChenIdx.ofLists_entries]
  induction s generalizing xs with
  | nil => cases xs with | nil => rfl | cons _ _ => cases hlen
  | cons a as ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs' =>
      simp only [List.zip_cons_cons, List.map_cons, Prod.map_apply, id_eq]
      exact congrArg ((a, σ x) :: ·) (ih xs' (Nat.succ.inj hlen) (List.nodup_cons.mp hnodup).2)

theorem ChenIdx.relabel_unitOfVars (σ : ℕ+ ↪ ℕ+) (xs : List ℕ+) (hnodup : xs.Nodup) :
    (ChenIdx.unitOfVars xs hnodup).relabel σ =
      ChenIdx.unitOfVars (xs.map σ) (hnodup.map σ.injective) := by
  simp only [ChenIdx.unitOfVars_def, ChenIdx.relabel_ofLists, List.length_map]

/-- Linear variable-relabelling map on `ChenFractionSpace` induced by `σ : ℕ+ ↪ ℕ+`. -/
noncomputable def chenRelabel (σ : ℕ+ ↪ ℕ+) : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace :=
  chenBasis.constr ℚ fun idx ↦ chenFrac (idx.relabel σ)

theorem chenRelabel_def (σ : ℕ+ ↪ ℕ+) :
    chenRelabel σ = chenBasis.constr ℚ fun idx ↦ chenFrac (idx.relabel σ) := by
  unfold chenRelabel; rfl

@[simp, grind =]
theorem chenRelabel_chenFrac (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) :
    chenRelabel σ (chenFrac idx) = chenFrac (idx.relabel σ) := by
  change (chenBasis.constr ℚ _) (chenBasis idx) = _
  rw [Module.Basis.constr_basis]

@[grind =]
theorem chenRelabel_one (σ : ℕ+ ↪ ℕ+) : chenRelabel σ 1 = 1 := by
  rw [one_eq_chenFrac_empty, chenRelabel_chenFrac, ChenIdx.relabel_empty]

/-- Variable relabelling commutes with the descent projection `piHom`. -/
theorem piHom_comp_chenRelabel (σ : ℕ+ ↪ ℕ+) :
    piHom.toLinearMap ∘ₗ chenRelabel σ = piHom.toLinearMap := by
  apply chenBasis.ext; intro idx
  change piHom (chenRelabel σ (chenFrac idx)) = piHom (chenFrac idx)
  rw [chenRelabel_chenFrac, piHom_chenFrac, piHom_chenFrac]
  congr 1
  simp [ChenIdx.relabel_entries, List.map_map, Function.comp_def]

@[simp]
theorem piHom_chenRelabel (σ : ℕ+ ↪ ℕ+) (f : ChenFractionSpace) :
    piHom (chenRelabel σ f) = piHom f :=
  DFunLike.congr_fun (piHom_comp_chenRelabel σ) f

@[simp]
theorem piTensor_comp_map_chenRelabel (σ : ℕ+ ↪ ℕ+) :
    piTensor ∘ₗ TensorProduct.map (chenRelabel σ) (chenRelabel σ) = piTensor := by
  apply TensorProduct.ext'; intro a b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, piTensor_tmul, piHom_chenRelabel]

@[simp]
theorem piTensor_map_chenRelabel (σ : ℕ+ ↪ ℕ+) (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    piTensor (TensorProduct.map (chenRelabel σ) (chenRelabel σ) z) = piTensor z :=
  DFunLike.congr_fun (piTensor_comp_map_chenRelabel σ) z

private lemma piHom_zero : piHom (0 : ChenFractionSpace) = 0 := piHom.toLinearMap.map_zero

private lemma piHom_smul (q : ℚ) (f : ChenFractionSpace) : piHom (q • f) = q • piHom f :=
  piHom.toLinearMap.map_smul q f

private def liftZero (σ : ℕ+ ↪ ℕ+) (n : ℕ) : ℕ :=
  if h : 0 < n then (σ ⟨n, h⟩).val else 0

@[simp]
private lemma liftZero_zero (σ : ℕ+ ↪ ℕ+) : liftZero σ 0 = 0 := rfl

@[simp]
private lemma liftZero_pnat (σ : ℕ+ ↪ ℕ+) (i : ℕ+) : liftZero σ i.val = (σ i).val := by
  simp only [liftZero, i.pos, ↓reduceDIte]
  exact congrArg (fun x : ℕ+ ↦ (σ x).val) (PNat.eq rfl)

private lemma chenPartial_liftZero_comp_chenRelabel (σ : ℕ+ ↪ ℕ+) (k : ℕ) :
    chenPartial (liftZero σ k) ∘ₗ chenRelabel σ = chenRelabel σ ∘ₗ chenPartial k := by
  apply chenBasis.ext; intro idx
  change chenPartial (liftZero σ k) (chenRelabel σ (chenFrac idx)) =
    chenRelabel σ (chenPartial k (chenFrac idx))
  rw [chenRelabel_chenFrac]
  by_cases hk : 0 < k
  · let kp : ℕ+ := ⟨k, hk⟩
    have hkp : liftZero σ k = (σ kp).val := liftZero_pnat σ kp
    rw [hkp]
    change chenPartial (σ kp).val (chenFrac (idx.relabel σ)) =
      chenRelabel σ (chenPartial kp.val (chenFrac idx))
    by_cases hmem : kp ∈ idx.varFinset
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ChenIdx.mem_varFinset_iff.mp hmem)
      have hm' : m < idx.entries.length := by simpa using hm
      let r : Fin idx.entries.length := ⟨m, hm'⟩
      let r' : Fin (idx.relabel σ).entries.length :=
        ⟨m, by rw [ChenIdx.relabel_entries_length]; exact hm'⟩
      have hkp_eq : kp = (idx.entries[r]).2 := by simpa [r] using hget.symm
      have hskp_eq : σ kp = ((idx.relabel σ).entries[r']).2 := by
        simp [r', ChenIdx.relabel_entries, hkp_eq, r]
      rw [show kp.val = (idx.entries[r]).2.val from congrArg PNat.val hkp_eq,
        show (σ kp).val = ((idx.relabel σ).entries[r']).2.val from congrArg PNat.val hskp_eq,
        chenPartial_chenFrac_of_eq, chenPartial_chenFrac_of_eq, map_sum]
      refine Fintype.sum_equiv (finCongr (idx.relabel_entries_length σ)) _ _ fun j ↦ ?_
      have hj_le : j.val ≤ r'.val ↔ (finCongr (idx.relabel_entries_length σ) j).val ≤ r.val := by
        simp only [finCongr_apply, Fin.val_cast, r', r]
      by_cases hle : j.val ≤ r'.val
      · have hle' : (finCongr (idx.relabel_entries_length σ) j).val ≤ r.val := hj_le.mp hle
        rw [ite_eq_left hle, ite_eq_left hle', map_smul, chenRelabel_chenFrac,
          ChenIdx.relabel_incExp]
        congr 2
        simp [ChenIdx.relabel_entries]
      · have hle' : ¬ (finCongr (idx.relabel_entries_length σ) j).val ≤ r.val := mt hj_le.mpr hle
        rw [ite_eq_right hle, ite_eq_right hle', map_zero]
    · have hnot' : σ kp ∉ (idx.relabel σ).varFinset := by
        rw [ChenIdx.relabel_varFinset, Finset.mem_map]
        rintro ⟨a, ha, ha_eq⟩
        exact hmem ((σ.injective ha_eq) ▸ ha)
      rw [chenPartial_chenFrac_of_notMem hnot', chenPartial_chenFrac_of_notMem hmem, map_zero]
  · simp [Nat.eq_zero_of_not_pos hk]

private lemma chenDiffDeriv_liftZero_comp_chenRelabel (σ : ℕ+ ↪ ℕ+) (i j : ℕ) :
    chenDiffDeriv (liftZero σ i) (liftZero σ j) ∘ₗ chenRelabel σ =
      chenRelabel σ ∘ₗ chenDiffDeriv i j := by
  simp only [chenDiffDeriv_def, LinearMap.sub_comp, LinearMap.comp_sub,
    chenPartial_liftZero_comp_chenRelabel]

private lemma chenDiffStep_map_chenRelabel (σ : ℕ+ ↪ ℕ+) (i j : ℕ) :
    TensorProduct.map (chenRelabel σ) (chenRelabel σ) ∘ₗ chenDiffStep i j =
      chenDiffStep (liftZero σ i) (liftZero σ j) ∘ₗ
        TensorProduct.map (chenRelabel σ) (chenRelabel σ) := by
  apply TensorProduct.ext'; intro a b
  have h1 := DFunLike.congr_fun (chenDiffDeriv_liftZero_comp_chenRelabel σ i j) a
  have h2 := DFunLike.congr_fun (chenDiffDeriv_liftZero_comp_chenRelabel σ i j) b
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.comp_apply, chenDiffStep_tmul, map_add, TensorProduct.map_tmul, ← h1, ← h2]

private lemma chenCoprod_chenFrac_relabel (σ : ℕ+ ↪ ℕ+) (idx : ChenIdx) :
    chenCoprod (chenRelabel σ (chenFrac idx)) =
      TensorProduct.map (chenRelabel σ) (chenRelabel σ) (chenCoprod (chenFrac idx)) := by
  refine chenIdx_weight_rec' (P := fun id0 ↦ chenCoprod (chenRelabel σ (chenFrac id0)) =
    TensorProduct.map (chenRelabel σ) (chenRelabel σ) (chenCoprod (chenFrac id0)))
    (fun xs hnodup ↦ ?_) (fun id0 r ih ↦ ?_) idx
  · rw [chenRelabel_chenFrac, ChenIdx.relabel_unitOfVars, chenCoprod_chenFrac_unit,
      chenCoprod_chenFrac_unit, map_sum, List.length_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.map_tmul, chenRelabel_chenFrac, chenRelabel_chenFrac,
      ChenIdx.relabel_unitOfVars, ChenIdx.relabel_unitOfVars]
    congr 1
    · exact chenFrac_unitOfVars_congr' _ _ (by rw [List.map_take])
    · exact chenFrac_unitOfVars_congr' _ _ (by rw [List.map_drop])
  · rw [chenRelabel_chenFrac, ChenIdx.relabel_incExp, chenCoprod_chenFrac_incExp,
      chenCoprod_chenFrac_incExp, map_smul]
    let r' : Fin (id0.relabel σ).entries.length := ⟨r.val, by simp⟩
    have h1 : (((id0.relabel σ).entries[r']).1.val : ℚ) = ((id0.entries[r]).1.val : ℚ) := by
      simp [r', ChenIdx.relabel_entries]
    have h2 : ((id0.relabel σ).entries[r']).2.val = liftZero σ (id0.entries[r]).2.val := by
      simp [r', ChenIdx.relabel_entries]
    have h3 :
        (if h : 0 < r'.val then ((id0.relabel σ).entries[r'.val - 1]).2.val else 0) =
          liftZero σ (if h : 0 < r.val then (id0.entries[r.val - 1]).2.val else 0) := by
      by_cases hr0 : 0 < r.val
      · simp [r', hr0, ChenIdx.relabel_entries]
      · simp [r', hr0]
    rw [show (⟨r.val, by simp⟩ : Fin (id0.relabel σ).entries.length) = r' from rfl,
      h1, h2, h3, ← chenRelabel_chenFrac σ id0, ih]
    have hstep := DFunLike.congr_fun
      (chenDiffStep_map_chenRelabel σ (id0.entries[r]).2.val
        (if h : 0 < r.val then (id0.entries[r.val - 1]).2.val else 0))
      (chenCoprod (chenFrac id0))
    simp only [LinearMap.comp_apply] at hstep
    rw [hstep]

/-- Relabelling equivariance (`L1241–1244`): $\Delta^{\mathrm{Ch}}$ commutes with variable
relabelling $\mathrm{relab}_\sigma$ along any injection $\sigma : \mathbb{N}_+ \hookrightarrow
\mathbb{N}_+$. -/
theorem chenCoprod_comp_chenRelabel (σ : ℕ+ ↪ ℕ+) :
    chenCoprod ∘ₗ chenRelabel σ =
      TensorProduct.map (chenRelabel σ) (chenRelabel σ) ∘ₗ chenCoprod := by
  apply chenBasis.ext; intro idx
  exact chenCoprod_chenFrac_relabel σ idx

theorem chenCoprod_chenFrac_relabel_ofLists (σ : ℕ+ ↪ ℕ+) (s xs : List ℕ+)
    (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    chenCoprod (chenFrac (ChenIdx.ofLists s (xs.map σ) (by simp [hlen])
        (hnodup.map σ.injective))) =
      TensorProduct.map (chenRelabel σ) (chenRelabel σ)
        (chenCoprod (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) := by
  rw [← ChenIdx.relabel_ofLists σ s xs hlen hnodup, ← chenRelabel_chenFrac]
  exact chenCoprod_chenFrac_relabel σ _

private lemma exists_perm_map_eq :
    ∀ (xs ys : List ℕ+), xs.length = ys.length → xs.Nodup → ys.Nodup →
      ∃ σ : Equiv.Perm ℕ+, xs.map σ = ys
  | [], [], _, _, _ => ⟨1, rfl⟩
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen
  | x :: xs, y :: ys, hlen, hndx, hndy => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hndx).1
    have hy_not : y ∉ ys := (List.nodup_cons.mp hndy).1
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq xs ys (Nat.succ.inj hlen)
      (List.nodup_cons.mp hndx).2 (List.nodup_cons.mp hndy).2
    let σ : Equiv.Perm ℕ+ := Equiv.swap (τ x) y * τ
    refine ⟨σ, ?_⟩
    rw [List.map_cons]
    congr 1
    · simp [σ]
    · rw [← hτ]
      refine List.map_congr_left fun z hz ↦ ?_
      have hne1 : τ z ≠ τ x := fun h ↦ hx_not ((τ.injective h) ▸ hz)
      have hne2 : τ z ≠ y := by
        intro h
        apply hy_not
        rw [← hτ, ← h]
        exact List.mem_map_of_mem hz
      change Equiv.swap (τ x) y (τ z) = τ z
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Lemma 4.6 (`lem:nodependchoice`, `L1245–1248`):
$(\pi \otimes \pi)\Delta^{\mathrm{Ch}}\binom{s_1,\dots,s_k}{x_{i_1},\dots,x_{i_k}}$ does not
depend on the choice of distinct variables $i_1, \dots, i_k \in \mathbb{N}_+$. -/
theorem piTensor_chenCoprod_indep_vars (s xs ys : List ℕ+)
    (hx : s.length = xs.length) (hy : s.length = ys.length)
    (hndx : xs.Nodup) (hndy : ys.Nodup) :
    piTensor (chenCoprod (chenFrac (ChenIdx.ofLists s xs hx hndx))) =
      piTensor (chenCoprod (chenFrac (ChenIdx.ofLists s ys hy hndy))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq xs ys (hx.symm.trans hy) hndx hndy
  have hrel := chenCoprod_chenFrac_relabel_ofLists σ.toEmbedding s xs hx hndx
  have hcongr := chenFrac_ofLists_congr (by simp [hx]) (hndx.map σ.toEmbedding.injective)
    hy hndy rfl (by simpa using hσ)
  rw [← hcongr, hrel, piTensor_map_chenRelabel]

/-! ### Part 2: Descended Coproduct `descCoprod` and Theorem 4.8 (`t:deschopf`) -/

/-- Canonical standard variable list `[1, 2, ..., k] : List ℕ+`. -/
def stdVars (k : ℕ) : List ℕ+ :=
  List.ofFn fun r : Fin k ↦ r.val.succPNat

theorem stdVars_def (k : ℕ) :
    stdVars k = List.ofFn fun r : Fin k ↦ r.val.succPNat := by
  unfold stdVars; rfl

@[simp]
theorem stdVars_length (k : ℕ) : (stdVars k).length = k := by
  simp [stdVars_def]

theorem stdVars_nodup (k : ℕ) : (stdVars k).Nodup := by
  rw [stdVars_def, List.nodup_ofFn]
  intro i j hij
  have h := congrArg PNat.val hij
  simp only [Nat.succPNat_coe] at h
  exact Fin.ext (by omega)

@[simp]
theorem stdVars_getElem (k : ℕ) {r : ℕ} (hr : r < (stdVars k).length) :
    ((stdVars k)[r]).val = r + 1 := by
  simp [stdVars_def]

/-- Shifted disjoint variable list `[n + 1, n + 2, ..., n + k] : List ℕ+`. -/
def shiftedVars (n k : ℕ) : List ℕ+ :=
  List.ofFn fun r : Fin k ↦ (n + r.val).succPNat

theorem shiftedVars_def (n k : ℕ) :
    shiftedVars n k = List.ofFn fun r : Fin k ↦ (n + r.val).succPNat := by
  unfold shiftedVars; rfl

@[simp]
theorem shiftedVars_length (n k : ℕ) : (shiftedVars n k).length = k := by
  simp [shiftedVars_def]

theorem shiftedVars_nodup (n k : ℕ) : (shiftedVars n k).Nodup := by
  rw [shiftedVars_def, List.nodup_ofFn]
  intro i j hij
  have h := congrArg PNat.val hij
  simp only [Nat.succPNat_coe] at h
  exact Fin.ext (by omega)

@[simp]
theorem shiftedVars_getElem (n k : ℕ) {r : ℕ} (hr : r < (shiftedVars n k).length) :
    ((shiftedVars n k)[r]).val = n + r + 1 := by
  simp [shiftedVars_def]

theorem stdVars_take (j k : ℕ) (hjk : j ≤ k) : (stdVars k).take j = stdVars j := by
  apply List.ext_getElem (by simp [hjk])
  intro r hr₁ _
  apply PNat.eq
  have hrk : r < (stdVars k).length := by simp at hr₁; simp; omega
  have hrj : r < (stdVars j).length := by simp at hr₁; simp; omega
  rw [List.getElem_take, stdVars_getElem k hrk, stdVars_getElem j hrj]

theorem stdVars_drop (j k : ℕ) (hjk : j ≤ k) : (stdVars k).drop j = shiftedVars j (k - j) := by
  apply List.ext_getElem (by simp)
  intro r hr₁ _
  apply PNat.eq
  have hrk : j + r < (stdVars k).length := by simp at hr₁; simp; omega
  have hrs : r < (shiftedVars j (k - j)).length := by simp at hr₁; simp; omega
  rw [List.getElem_drop, stdVars_getElem k hrk, shiftedVars_getElem j (k - j) hrs]

theorem disjoint_stdVars_shiftedVars (n m : ℕ) :
    Disjoint (stdVars n).toFinset (shiftedVars n m).toFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [List.mem_toFinset, stdVars_def, List.mem_ofFn] at hv1
  rw [List.mem_toFinset, shiftedVars_def, List.mem_ofFn] at hv2
  rcases hv1 with ⟨i, rfl⟩
  rcases hv2 with ⟨j, hj⟩
  have hval := congrArg PNat.val hj
  simp only [Nat.succPNat_coe] at hval
  omega

/-- Equation `eq:descop`: the descended coproduct $\Delta' : \mathcal{H}_{\mathbb{Z}_{\ge 1}}
\to \mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$,
defined on the basis `mzvBasis` via $(\pi \otimes \pi) \circ \Delta^{\mathrm{Ch}}$ using canonical
distinct variables `stdVars s.length`. -/
noncomputable def descCoprod :
    MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  mzvBasis.constr ℚ fun s ↦
    piTensor (chenCoprod (chenFrac (ChenIdx.ofLists s (stdVars s.length)
      (stdVars_length s.length).symm (stdVars_nodup s.length))))

theorem descCoprod_def :
    descCoprod = mzvBasis.constr ℚ fun s ↦
      piTensor (chenCoprod (chenFrac (ChenIdx.ofLists s (stdVars s.length)
        (stdVars_length s.length).symm (stdVars_nodup s.length)))) := by
  unfold descCoprod; rfl

/-- Evaluation of `descCoprod` on `mzvVec s` via any distinct variable list `xs` of length
`s.length` (`eq:descop`, Lemma 4.6). -/
theorem descCoprod_mzvVec (s xs : List ℕ+) (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    descCoprod (mzvVec s) =
      piTensor (chenCoprod (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) := by
  conv_lhs => rw [← mzvBasis_apply s, descCoprod_def, Module.Basis.constr_basis]
  exact piTensor_chenCoprod_indep_vars s (stdVars s.length) xs
    (stdVars_length s.length).symm hlen (stdVars_nodup s.length) hnodup

@[simp, grind =]
theorem descCoprod_one : descCoprod (1 : MzvShuffleAlgebra) = 1 ⊗ₜ[ℚ] 1 := by
  rw [mzvShuffle_one_def, descCoprod_mzvVec [] [] rfl List.nodup_nil,
    ChenIdx.ofLists_nil, chenCoprod_chenFrac_empty, piTensor_tmul, piHom_chenFrac,
    ChenIdx.empty_entries, List.map_nil, ← mzvShuffle_one_def]

/-- Equation `eq:pidelta` (right square of diagram `L1266–1269`):
$\Delta' \circ \pi = (\pi \otimes \pi) \circ \Delta^{\mathrm{Ch}}$. -/
theorem descCoprod_comp_pi :
    descCoprod ∘ₗ piHom.toLinearMap = piTensor ∘ₗ chenCoprod := by
  apply chenBasis.ext; intro idx
  change descCoprod (piHom (chenFrac idx)) = piTensor (chenCoprod (chenFrac idx))
  rw [piHom_chenFrac, descCoprod_mzvVec (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
    (by simp) idx.nodup_vars]
  have hidx : ChenIdx.ofLists (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
      (by simp) idx.nodup_vars = idx := by
    ext1; rw [ChenIdx.ofLists_entries]
    induction idx.entries with
    | nil => rfl
    | cons p rest ih => exact congrArg (p :: ·) ih
  rw [hidx]

theorem descCoprod_piHom_apply (f : ChenFractionSpace) :
    descCoprod (piHom f) = piTensor (chenCoprod f) :=
  DFunLike.congr_fun descCoprod_comp_pi f

/-- Left square of diagram `L1266–1269`: $\pi \circ m_{\mathbb{Q} F^{\mathrm{Ch}}} =
\mu_{\mathcal{H}} \circ (\pi \otimes \pi)$ on `localTensor ℚ ChenFractionSpace`. -/
theorem piHom_lmulTensor :
    piHom.toLinearMap ∘ₗ lmulTensor (R := ℚ) (A := ChenFractionSpace) =
      LinearMap.mul' ℚ MzvShuffleAlgebra ∘ₗ piTensor ∘ₗ
        (localTensor ℚ ChenFractionSpace).subtype := by
  apply LinearMap.ext; rintro ⟨t, ht⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  refine Submodule.span_induction
    (p := fun x hx ↦ piHom.toLinearMap (lmulTensor ⟨x, hx⟩) =
      LinearMap.mul' ℚ MzvShuffleAlgebra (piTensor x))
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, b, hab, rfl⟩
    change piHom (lmulTensor ⟨a ⊗ₜ[ℚ] b, _⟩) = _
    rw [lmulTensor_tmul hab, piHom_lmul hab, piTensor_tmul, LinearMap.mul'_apply]
  · change piHom.toLinearMap (lmulTensor 0) = LinearMap.mul' ℚ MzvShuffleAlgebra (piTensor 0)
    simp
  · intro x y hx hy ihx ihy
    have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : localTensor ℚ ChenFractionSpace) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, map_add, map_add, map_add, map_add, ihx, ihy]
  · intro q x hx ihx
    have hsm : (⟨q • x, Submodule.smul_mem _ q hx⟩ : localTensor ℚ ChenFractionSpace) =
        q • ⟨x, hx⟩ := rfl
    rw [hsm, map_smul, map_smul, map_smul, map_smul, ihx]

/-- Lemma 4.7 (`lem:only 1`, `L1272–1279`): for any disjoint variable lists `xs` and `ys`,
$(\pi \otimes \pi)\Delta^{\mathrm{Ch}}\!\left(\binom{s}{x_{i}} \cdot \binom{t}{x_{j}}\right) =
\Delta'([s] \overline{\sha} [t])$. -/
theorem piTensor_chenCoprod_lmul_eq_descCoprod_mul
    (s xs t ys : List ℕ+) (hs : s.length = xs.length) (ht : t.length = ys.length)
    (hndx : xs.Nodup) (hndy : ys.Nodup)
    (hloc : IsLocal (chenFrac (ChenIdx.ofLists s xs hs hndx))
      (chenFrac (ChenIdx.ofLists t ys ht hndy))) :
    piTensor (chenCoprod (lmul (chenFrac (ChenIdx.ofLists s xs hs hndx))
      (chenFrac (ChenIdx.ofLists t ys ht hndy)) hloc)) =
      descCoprod (mzvVec s * mzvVec t) := by
  rw [← descCoprod_piHom_apply, piHom_lmul hloc, piHom_chenFrac_ofLists,
    piHom_chenFrac_ofLists]

theorem mzvCounit_comp_pi : mzvCounit ∘ₗ piHom.toLinearMap = chenCounit := by
  apply chenBasis.ext; intro idx
  change mzvCounit (piHom (chenFrac idx)) = chenCounit (chenFrac idx)
  rw [piHom_chenFrac, mzvCounit_mzvVec, chenCounit_chenFrac]
  by_cases hem : idx = ChenIdx.empty
  · subst hem; simp
  · have hne : idx.entries.map Prod.fst ≠ [] := fun h ↦ hem (by
      ext1
      have hl : idx.entries.length = 0 := by simpa using congrArg List.length h
      exact List.eq_nil_of_length_eq_zero hl)
    simp [hem, hne]

@[simp]
theorem mzvCounit_piHom (f : ChenFractionSpace) : mzvCounit (piHom f) = chenCounit f :=
  DFunLike.congr_fun mzvCounit_comp_pi f

private lemma piTensor3_rTensor_chenCoprod (f : ChenFractionSpace) :
    LinearMap.rTensor MzvShuffleAlgebra descCoprod (piTensor (chenCoprod f)) =
      TensorProduct.map piTensor piHom.toLinearMap
        (LinearMap.rTensor ChenFractionSpace chenCoprod (chenCoprod f)) := by
  induction chenCoprod f using TensorProduct.inductionOn with
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul a b =>
    simp only [piTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
      descCoprod_piHom_apply]
    rfl

private lemma piTensor3_lTensor_chenCoprod (f : ChenFractionSpace) :
    LinearMap.lTensor MzvShuffleAlgebra descCoprod (piTensor (chenCoprod f)) =
      TensorProduct.map piHom.toLinearMap piTensor
        (LinearMap.lTensor ChenFractionSpace chenCoprod (chenCoprod f)) := by
  induction chenCoprod f using TensorProduct.inductionOn with
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul a b =>
    simp only [piTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      descCoprod_piHom_apply]
    rfl

private lemma assoc_map_piTensor3 (z : (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) ⊗[ℚ]
    ChenFractionSpace) :
    (TensorProduct.assoc ℚ MzvShuffleAlgebra MzvShuffleAlgebra MzvShuffleAlgebra)
        (TensorProduct.map piTensor piHom.toLinearMap z) =
      TensorProduct.map piHom.toLinearMap piTensor
        ((TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul uv c =>
    induction uv using TensorProduct.inductionOn with
    | add x y ihx ihy => simp only [TensorProduct.add_tmul, map_add, ihx, ihy]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, piTensor_tmul, TensorProduct.assoc_tmul]
      rfl

/-- Coassociativity of the descended coproduct `descCoprod` (`L1287–1295`). -/
theorem descCoprod_coassoc :
    ↑(TensorProduct.assoc ℚ MzvShuffleAlgebra MzvShuffleAlgebra MzvShuffleAlgebra) ∘ₗ
        LinearMap.rTensor MzvShuffleAlgebra descCoprod ∘ₗ descCoprod =
      LinearMap.lTensor MzvShuffleAlgebra descCoprod ∘ₗ descCoprod := by
  apply LinearMap.ext; intro x
  obtain ⟨f, rfl⟩ := piHom_surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, descCoprod_piHom_apply,
    piTensor3_rTensor_chenCoprod, assoc_map_piTensor3, piTensor3_lTensor_chenCoprod]
  have hco := DFunLike.congr_fun chenCoprod_coassoc f
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  rw [hco]

/-- Right counitality $(\varepsilon_{\ge 1} \otimes \mathrm{id}) \circ \Delta' =
1 \otimes \mathrm{id}$. -/
theorem rTensor_mzvCounit_comp_descCoprod :
    LinearMap.rTensor MzvShuffleAlgebra mzvCounit ∘ₗ descCoprod =
      (TensorProduct.mk ℚ ℚ MzvShuffleAlgebra) 1 := by
  apply LinearMap.ext; intro x
  obtain ⟨f, rfl⟩ := piHom_surjective x
  simp only [LinearMap.comp_apply, descCoprod_piHom_apply]
  have hcomm : ∀ z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace,
      LinearMap.rTensor MzvShuffleAlgebra mzvCounit (piTensor z) =
        LinearMap.lTensor ℚ piHom.toLinearMap
          (LinearMap.rTensor ChenFractionSpace chenCounit z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | tmul a b =>
      simp only [piTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, mzvCounit_piHom]
      rfl
  rw [hcomm]
  have hr := DFunLike.congr_fun rTensor_chenCounit_comp_chenCoprod f
  simp only [LinearMap.comp_apply] at hr
  rw [hr]
  rfl

/-- Left counitality $(\mathrm{id} \otimes \varepsilon_{\ge 1}) \circ \Delta' =
\mathrm{id} \otimes 1$. -/
theorem lTensor_mzvCounit_comp_descCoprod :
    LinearMap.lTensor MzvShuffleAlgebra mzvCounit ∘ₗ descCoprod =
      (TensorProduct.mk ℚ MzvShuffleAlgebra ℚ).flip 1 := by
  apply LinearMap.ext; intro x
  obtain ⟨f, rfl⟩ := piHom_surjective x
  simp only [LinearMap.comp_apply, descCoprod_piHom_apply]
  have hcomm : ∀ z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace,
      LinearMap.lTensor MzvShuffleAlgebra mzvCounit (piTensor z) =
        LinearMap.rTensor ℚ piHom.toLinearMap
          (LinearMap.lTensor ChenFractionSpace chenCounit z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | tmul a b =>
      simp only [piTensor_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, mzvCounit_piHom]
      rfl
  rw [hcomm]
  have hl := DFunLike.congr_fun lTensor_chenCounit_comp_chenCoprod f
  simp only [LinearMap.comp_apply] at hl
  rw [hl]
  rfl

/-- Multiplicativity of `descCoprod` (`L1306–1317`). -/
theorem descCoprod_mul (x y : MzvShuffleAlgebra) :
    descCoprod (x * y) = descCoprod x * descCoprod y := by
  have hbasis : ∀ s t : List ℕ+,
      descCoprod (mzvVec s * mzvVec t) = descCoprod (mzvVec s) * descCoprod (mzvVec t) := by
    intro s t
    let xs := stdVars s.length
    let ys := shiftedVars s.length t.length
    let f := chenFrac (ChenIdx.ofLists s xs (stdVars_length s.length).symm
      (stdVars_nodup s.length))
    let g := chenFrac (ChenIdx.ofLists t ys (shiftedVars_length s.length t.length).symm
      (shiftedVars_nodup s.length t.length))
    have hloc : IsLocal f g := by
      rw [chenFrac_isLocal_iff, ChenIdx.varFinset_ofLists, ChenIdx.varFinset_ofLists]
      exact disjoint_stdVars_shiftedVars s.length t.length
    obtain ⟨L₁, L₂, hloc', hsL, htL, hmulL⟩ := chenCoprod_lmul hloc
    rw [← piTensor_chenCoprod_lmul_eq_descCoprod_mul s xs t ys _ _ _ _ hloc, hmulL,
      piTensor_listTensorLmul_eq_mul, ← hsL, ← htL,
      ← descCoprod_mzvVec s xs (stdVars_length s.length).symm (stdVars_nodup s.length),
      ← descCoprod_mzvVec t ys (shiftedVars_length s.length t.length).symm
        (shiftedVars_nodup s.length t.length)]
  have hx := mzvBasis.linearCombination_repr x
  have hy := mzvBasis.linearCombination_repr y
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx hy
  conv_lhs => rw [← hx, ← hy, Finset.sum_mul]
  rw [map_sum]
  conv_rhs => rw [← hx, ← hy, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm,
    mzvBasis_apply, mzvBasis_apply, hbasis s t]

/-- Coalgebra instance on `MzvShuffleAlgebra` with descended coproduct `descCoprod` and counit
`mzvCounit` (`t:deschopf`). -/
noncomputable instance instCoalgebraMzvShuffleAlgebra : Coalgebra ℚ MzvShuffleAlgebra where
  comul := descCoprod
  counit := mzvCounit
  coassoc := descCoprod_coassoc
  rTensor_counit_comp_comul := rTensor_mzvCounit_comp_descCoprod
  lTensor_counit_comp_comul := lTensor_mzvCounit_comp_descCoprod

/-- Bialgebra instance on `MzvShuffleAlgebra` with descended coproduct `descCoprod`
(`t:deschopf`). -/
noncomputable instance instBialgebraMzvShuffleAlgebra : Bialgebra ℚ MzvShuffleAlgebra :=
  Bialgebra.mk' ℚ MzvShuffleAlgebra mzvCounit_one
    (fun {a b} ↦ mzvCounit_mul a b)
    (by change descCoprod 1 = 1; rw [descCoprod_one, ← Algebra.TensorProduct.one_def])
    (fun {a b} ↦ descCoprod_mul a b)

private lemma indexWeight_eq_zero_iff {s : List ℕ+} : indexWeight s = 0 ↔ s = [] := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ indexWeight_nil⟩
  cases s with
  | nil => rfl
  | cons a _ =>
    have := a.pos
    rw [indexWeight_cons] at hw
    omega

private lemma indexWeight_eq_sum (s : List ℕ+) : indexWeight s = (s.map PNat.val).sum := by
  induction s with
  | nil => simp
  | cons a s ih => rw [indexWeight_cons, List.map_cons, List.sum_cons, ih]

private lemma finset_sum_submodule_le {ι V : Type*} [AddCommMonoid V] [Module ℚ V]
    {s : Finset ι} {f : ι → Submodule ℚ V} {M : Submodule ℚ V} (h : ∀ i ∈ s, f i ≤ M) :
    (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Submodule.add_eq_sup]
    exact sup_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma descCoprod_mem_antidiagonal :
    ∀ ⦃n : ℕ⦄ ⦃x : MzvShuffleAlgebra⦄, x ∈ mzvWeightSubmodule n →
      descCoprod x ∈ ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map (mzvWeightSubmodule ij.1).subtype
          (mzvWeightSubmodule ij.2).subtype) := by
  intro n x hx
  rw [mzvWeightSubmodule_def] at hx
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun q _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hx
  rintro _ ⟨s, rfl, rfl⟩
  let xs := stdVars s.length
  let idx := ChenIdx.ofLists s xs (stdVars_length s.length).symm (stdVars_nodup s.length)
  have hf_wt : chenFrac idx ∈ chenWeightSubmodule (indexWeight s) := by
    have hwt : idx.weight = indexWeight s := by
      rw [ChenIdx.weight_ofLists, indexWeight_eq_sum]
    rw [← hwt]
    exact chenFrac_mem_chenWeightSubmodule idx
  have hf_pol : chenFrac idx ∈ polar (∅ : Set ChenFractionSpace) := fun _ h ↦ h.elim
  have hcop := chenCoprod_mem_graded_polarLocalTensor ∅ (indexWeight s) hf_wt hf_pol
  rw [descCoprod_mzvVec s xs (stdVars_length s.length).symm (stdVars_nodup s.length)]
  change piTensor (chenCoprod (chenFrac idx)) ∈ _
  have hle :
      (∑ pq ∈ Finset.antidiagonal (indexWeight s),
        submoduleLocalTensor ℚ
          (chenWeightSubmodule pq.1 ⊓ polarSubmodule ℚ (∅ : Set ChenFractionSpace))
          (chenWeightSubmodule pq.2 ⊓ polarSubmodule ℚ (∅ : Set ChenFractionSpace))) ≤
      (∑ ij ∈ Finset.antidiagonal (indexWeight s),
        LinearMap.range (TensorProduct.map (mzvWeightSubmodule ij.1).subtype
          (mzvWeightSubmodule ij.2).subtype)).comap piTensor := by
    refine finset_sum_submodule_le fun pq hpq ↦ ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, piTensor_tmul]
    refine Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ LinearMap.range (TensorProduct.map
        (mzvWeightSubmodule ij.1).subtype (mzvWeightSubmodule ij.2).subtype))
      (fun _ _ ↦ bot_le) hpq ?_
    exact ⟨⟨piHom a, piHom_mem_mzvWeightSubmodule ha.1⟩ ⊗ₜ[ℚ]
      ⟨piHom b, piHom_mem_mzvWeightSubmodule hb.1⟩, rfl⟩
  exact hle hcop

/-- Connected `ℕ`-graded bialgebra instance on `MzvShuffleAlgebra` by `mzvWeightSubmodule`
(`t:deschopf`). -/
noncomputable instance instIsConnectedGradedMzvWeight :
    Bialgebra.IsConnectedGraded ℚ mzvWeightSubmodule where
  grade_zero_le_range := by
    intro x hx
    rw [mzvWeightSubmodule_def] at hx
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun q _ _ ha ↦ Submodule.smul_mem _ q ha) hx
    rintro _ ⟨s, hs, rfl⟩
    rw [indexWeight_eq_zero_iff] at hs
    subst hs
    exact ⟨1, by rw [Algebra.linearMap_apply, map_one, mzvShuffle_one_def]⟩
  counit_eq_zero_of_mem_pos _ hn _ hx := mzvCounit_eq_zero_of_mem_mzvWeightSubmodule hn hx
  comul_mem_antidiagonal _ _ hx := descCoprod_mem_antidiagonal hx

noncomputable instance instIsTakeuchiConilpotentMzvShuffleAlgebra :
    Bialgebra.IsTakeuchiConilpotent ℚ MzvShuffleAlgebra :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent mzvWeightSubmodule

/-- Connected graded Hopf algebra instance on `MzvShuffleAlgebra` with descended coproduct
`descCoprod` (`t:deschopf`), using Takeuchi's alternating convolution antipode. -/
noncomputable instance instHopfAlgebraMzvShuffleAlgebra : HopfAlgebra ℚ MzvShuffleAlgebra :=
  Bialgebra.hopfAlgebraOfConnectedGraded mzvWeightSubmodule

/-- Theorem 4.8 (`t:deschopf`, `L1281–1335`): `(MzvShuffleAlgebra, *, 1, descCoprod, mzvCounit)`
is a connected `ℕ`-graded bialgebra and hence a Hopf algebra with Takeuchi antipode. -/
theorem desc_hopf_algebra_theorem :
    Bialgebra.IsConnectedGraded ℚ mzvWeightSubmodule ∧
      Coalgebra.comul (R := ℚ) (A := MzvShuffleAlgebra) = descCoprod ∧
      Coalgebra.counit (R := ℚ) (A := MzvShuffleAlgebra) = mzvCounit ∧
      HopfAlgebra.antipode ℚ (A := MzvShuffleAlgebra) =
        Bialgebra.takeuchiAntipode ℚ MzvShuffleAlgebra :=
  ⟨inferInstance, rfl, rfl, Bialgebra.hopfAlgebraOfConnectedGraded_antipode mzvWeightSubmodule⟩

/-! ### Part 3: Section 4.3 Derivation-to-Coderivation Correspondence and Theorem 2.5(ii) -/

/-- Lemma 4.9(i) (`lem:partialanddelta`, `L1344–1346`): $\pi(\partial_i(1)) = \delta_i(\pi(1))$. -/
theorem piHom_chenPartial_one (i : ℕ) :
    piHom (chenPartial i 1) = mzvDelta (i : ℤ) (piHom 1) := by
  rw [chenPartial_one, piHom_zero, piHom_one, mzvDelta_one_elem]

/-- Lemma 4.9(ii)(a) (`lem:partialanddelta`, `L1358–1364`): for $1 \le i \le k$,
$\pi \partial_{\ell_i} \binom{s_1,\dots,s_k}{x_{\ell_1},\dots,x_{\ell_k}} =
\delta_i \pi \binom{s_1,\dots,s_k}{x_{\ell_1},\dots,x_{\ell_k}}$. -/
theorem piHom_chenPartial_ofLists_le (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ s.length) :
    piHom (chenPartial (xs[i - 1]'(by omega)).val
        (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) =
      mzvDelta (i : ℤ) (piHom (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) := by
  let idx := ChenIdx.ofLists s xs hlen hnodup
  let r : Fin idx.entries.length := ⟨i - 1, by simp [idx, ChenIdx.ofLists_entries, ← hlen]; omega⟩
  have hr_var : (idx.entries[r]).2.val = (xs[i - 1]'(by omega)).val := by
    simp [idx, r, ChenIdx.ofLists_entries]
  rw [← hr_var, chenPartial_chenFrac_of_eq idx r, piHom_chenFrac_ofLists,
    mzvDelta_mzvVec_of_le (by omega) (by omega)]
  change piHom.toLinearMap (∑ j : Fin idx.entries.length,
      if j.val ≤ r.val then ((idx.entries[j]).1.val : ℚ) • chenFrac (idx.incExp j) else 0) = _
  rw [map_sum]
  have hlen_eq : idx.entries.length = s.length := by simp [idx, ChenIdx.ofLists_entries, hlen]
  refine Fintype.sum_equiv (finCongr hlen_eq) _ _ fun j ↦ ?_
  have hj_le : j.val ≤ r.val ↔ ((finCongr hlen_eq j).val + 1 : ℤ) ≤ (i : ℤ) := by
    simp only [finCongr_apply, Fin.val_cast, r]; omega
  by_cases hcond : ((finCongr hlen_eq j).val + 1 : ℤ) ≤ (i : ℤ)
  · have hcond' : j.val ≤ r.val := hj_le.mpr hcond
    rw [ite_eq_left hcond', ite_eq_left hcond, map_smul]
    let j' : Fin s.length := finCongr hlen_eq j
    have hj_inc : idx.incExp j =
        ChenIdx.ofLists (incIndexAt s j') xs (by simp [hlen]) hnodup := by
      have hj_fin : j = ⟨j'.val, by simp [idx, ChenIdx.ofLists_entries, ← hlen]⟩ := Fin.ext rfl
      rw [hj_fin]
      refine (ChenIdx.incExp_ofLists s xs hlen hnodup j').trans ?_
      exact ChenIdx.ext (by simp [ChenIdx.ofLists_entries, incIndexAt_def])
    have hcoeff : (idx.entries[j]).1 = s[j'] := by
      change ((List.zip s xs)[j.val]'(by
        rw [List.length_zip, ← hlen, min_self]; exact j'.isLt)).1 = s[j'.val]'(j'.isLt)
      simp [j']
    change _ • piHom (chenFrac (idx.incExp j)) = _
    rw [hj_inc, piHom_chenFrac_ofLists, hcoeff]
  · have hcond' : ¬ j.val ≤ r.val := mt hj_le.mp hcond
    rw [ite_eq_right hcond', ite_eq_right hcond, map_zero]

/-- Lemma 4.9(ii)(b) (`lem:partialanddelta`, `L1365–1371`): for $i > k$ and any fresh variable
$v \notin \{x_{\ell_1}, \dots, x_{\ell_k}\}$,
$\pi \partial_v \binom{s_1,\dots,s_k}{x_{\ell_1},\dots,x_{\ell_k}} = 0 =
\delta_i \pi \binom{s_1,\dots,s_k}{x_{\ell_1},\dots,x_{\ell_k}}$. -/
theorem piHom_chenPartial_ofLists_gt (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) {i : ℕ} (hik : s.length < i) {v : ℕ+} (hv : v ∉ xs) :
    piHom (chenPartial v.val (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) =
      mzvDelta (i : ℤ) (piHom (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) := by
  have hnot : v ∉ (ChenIdx.ofLists s xs hlen hnodup).varFinset := by
    rw [ChenIdx.varFinset_ofLists, List.mem_toFinset]; exact hv
  rw [chenPartial_chenFrac_of_notMem hnot, piHom_zero, piHom_chenFrac_ofLists,
    mzvDelta_mzvVec_of_gt_length (by omega)]

/-- Canonical variable list `[ℓ 1, ℓ 2, ..., ℓ k]` along an embedding `ℓ : ℕ+ ↪ ℕ+`. -/
def varsPrefix (ℓ : ℕ+ ↪ ℕ+) (k : ℕ) : List ℕ+ :=
  List.ofFn fun r : Fin k ↦ ℓ r.val.succPNat

@[simp]
theorem varsPrefix_length (ℓ : ℕ+ ↪ ℕ+) (k : ℕ) : (varsPrefix ℓ k).length = k := by
  simp [varsPrefix]

theorem varsPrefix_nodup (ℓ : ℕ+ ↪ ℕ+) (k : ℕ) : (varsPrefix ℓ k).Nodup := by
  rw [varsPrefix, List.nodup_ofFn]
  intro i j hij
  exact Fin.ext (Nat.succ.inj (congrArg PNat.val (ℓ.injective hij)))

/-- Shifted variable list `[ℓ (k + 1), ..., ℓ (k + m)]` along an embedding `ℓ : ℕ+ ↪ ℕ+`. -/
def varsShift (ℓ : ℕ+ ↪ ℕ+) (k m : ℕ) : List ℕ+ :=
  List.ofFn fun r : Fin m ↦ ℓ (k + r.val).succPNat

@[simp]
theorem varsShift_length (ℓ : ℕ+ ↪ ℕ+) (k m : ℕ) : (varsShift ℓ k m).length = m := by
  simp [varsShift]

theorem varsShift_nodup (ℓ : ℕ+ ↪ ℕ+) (k m : ℕ) : (varsShift ℓ k m).Nodup := by
  rw [varsShift, List.nodup_ofFn]
  intro i j hij
  have h := congrArg PNat.val (ℓ.injective hij)
  simp only [Nat.succPNat_coe] at h
  exact Fin.ext (by omega)

/-- Unified Lemma 4.9(ii) (`lem:partialanddelta`) along any variable embedding
`ℓ : ℕ+ ↪ ℕ+`. -/
theorem piHom_chenPartial_emb (ℓ : ℕ+ ↪ ℕ+) (s : List ℕ+) (i : ℕ+) :
    piHom (chenPartial (ℓ i).val (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
        (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)))) =
      mzvDelta (i.val : ℤ) (piHom (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
        (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)))) := by
  have hi_pos : 1 ≤ i.val := i.pos
  by_cases hik : i.val ≤ s.length
  · have hget : ((varsPrefix ℓ s.length)[i.val - 1]'(by simp; omega)).val = (ℓ i).val := by
      simp only [varsPrefix, List.getElem_ofFn]
      have heq : (i.val - 1).succPNat = i := PNat.eq (by simp; omega)
      rw [heq]
    rw [← hget]
    exact piHom_chenPartial_ofLists_le s (varsPrefix ℓ s.length)
      (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length) i.pos hik
  · have hv : ℓ i ∉ varsPrefix ℓ s.length := by
      rw [varsPrefix, List.mem_ofFn]
      rintro ⟨r, hr⟩
      have h := congrArg PNat.val (ℓ.injective hr)
      simp only [Nat.succPNat_coe] at h
      omega
    exact piHom_chenPartial_ofLists_gt s (varsPrefix ℓ s.length)
      (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length) (by omega) hv

/-- **Erratum #3 counterexample (`Shuffle_Hopf_AlgebraMZV.tex`, Lemma 4.10, lines 1378–1379)**:
evaluating the literal first displayed equality with $B = \mathrm{id}$, $A = \mathrm{id}$,
$k = m = 1$, $s = [1]$, $t = [1]$, $\ell_1 = 1$, $\ell_2 = 2$, $i = 1$, and right-factor
variables $x_{\ell_{k+1}} = x_2$ yields $0 \ne \mathbf{1} \otimes [2]$. -/
theorem lem_tensorpartialanddelta_literal_first_eq_ne :
    piTensor (TensorProduct.map (LinearMap.id : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace)
        (chenPartial 1)
        ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists [1] [2] rfl (List.nodup_singleton 2)))) ≠
      mzvShiftTensor LinearMap.id mzvDelta 1
        (piTensor ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists [1] [2] rfl (List.nodup_singleton 2)))) := by
  have hnot : (1 : ℕ+) ∉ (ChenIdx.ofLists [1] [2] rfl (List.nodup_singleton 2)).varFinset := by
    rw [ChenIdx.varFinset_ofLists]; decide
  have hlhs :
      piTensor (TensorProduct.map (LinearMap.id : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace)
          (chenPartial 1)
          ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
            chenFrac (ChenIdx.ofLists [1] [2] rfl (List.nodup_singleton 2)))) = 0 := by
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change piTensor (1 ⊗ₜ[ℚ] chenPartial (1 : ℕ+).val _) = 0
    rw [chenPartial_chenFrac_of_notMem hnot, TensorProduct.tmul_zero, map_zero]
  have hrhs :
      mzvShiftTensor LinearMap.id mzvDelta 1
        (piTensor ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists [1] [2] rfl (List.nodup_singleton 2)))) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [2] := by
    rw [piTensor_tmul, piHom_one, piHom_chenFrac_ofLists, mzvShiftTensor_tmul_one_left,
      LinearMap.id_apply, mzvDelta_mzvVec_of_le le_rfl le_rfl]
    congr 1
    change ∑ r : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [incIndexAt_def]
    rfl
  rw [hlhs, hrhs]
  intro heq
  let φ : MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra →ₗ[ℚ] ℚ :=
    TensorProduct.lift
      (LinearMap.mk₂ ℚ (fun x y ↦ x.toFinsupp [] * y.toFinsupp [2])
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
  have h0 := congrArg φ heq.symm
  change (1 : MzvShuffleAlgebra).toFinsupp [] * (mzvVec [2]).toFinsupp [2] = 0 at h0
  rw [mzvShuffle_one_def, toFinsupp_mzvVec, toFinsupp_mzvVec, Finsupp.single_eq_same,
    Finsupp.single_eq_same, mul_one] at h0
  exact one_ne_zero h0

/-- **Repaired Lemma 4.10 (`lem:tensorpartialanddelta`, `L1375–1426`)**:
for any embedding $\ell : \mathbb{N}_+ \hookrightarrow \mathbb{N}_+$ and either
$(A, B) = (\mathrm{id}, \mathrm{id})$ or $(A, B) = (\delta_j, \partial_{\ell_j})$, all three
tensor-derivation identities hold (with the first identity using right-factor variables
$x_{\ell_1}, \dots, x_{\ell_m}$). -/
theorem lem_tensorpartialanddelta (ℓ : ℕ+ ↪ ℕ+)
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (B : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace)
    (hAB : (A = LinearMap.id ∧ B = LinearMap.id) ∨
      ∃ j : ℕ+, A = mzvDelta (j.val : ℤ) ∧ B = chenPartial (ℓ j).val)
    (s t : List ℕ+) (i : ℕ+) :
    (piTensor (TensorProduct.map B (chenPartial (ℓ i).val)
        ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists t (varsPrefix ℓ t.length)
            (varsPrefix_length ℓ t.length).symm (varsPrefix_nodup ℓ t.length)))) =
      mzvShiftTensor A mzvDelta (i.val : ℤ)
        (piTensor ((1 : ChenFractionSpace) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists t (varsPrefix ℓ t.length)
            (varsPrefix_length ℓ t.length).symm (varsPrefix_nodup ℓ t.length))))) ∧
    (piTensor (TensorProduct.map B (chenPartial (ℓ i).val)
        (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
          (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)) ⊗ₜ[ℚ]
          (1 : ChenFractionSpace))) =
      mzvShiftTensor A mzvDelta (i.val : ℤ)
        (piTensor (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
          (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)) ⊗ₜ[ℚ]
          (1 : ChenFractionSpace)))) ∧
    (piTensor (TensorProduct.map B (chenPartial (ℓ i).val)
        (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
          (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists t (varsShift ℓ s.length t.length)
            (varsShift_length ℓ s.length t.length).symm
            (varsShift_nodup ℓ s.length t.length)))) =
      mzvShiftTensor A mzvDelta (i.val : ℤ)
        (piTensor (chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
          (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.ofLists t (varsShift ℓ s.length t.length)
            (varsShift_length ℓ s.length t.length).symm
            (varsShift_nodup ℓ s.length t.length))))) := by
  have hleft : ∀ u : List ℕ+,
      piHom (B (chenFrac (ChenIdx.ofLists u (varsPrefix ℓ u.length)
        (varsPrefix_length ℓ u.length).symm (varsPrefix_nodup ℓ u.length)))) =
      A (mzvVec u) := fun u ↦ by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · simp only [LinearMap.id_apply, piHom_chenFrac_ofLists]
    · rw [piHom_chenPartial_emb ℓ u j, piHom_chenFrac_ofLists]
  refine ⟨?_, ?_, ?_⟩
  · simp only [TensorProduct.map_tmul, piTensor_tmul, piHom_one, mzvShiftTensor_tmul_one_left]
    rcases hAB with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · simp only [LinearMap.id_apply, piHom_one, piHom_chenPartial_emb ℓ t i,
        piHom_chenFrac_ofLists]
    · simp only [chenPartial_one, piHom_zero, TensorProduct.zero_tmul, mzvDelta_one_elem]
  · simp only [TensorProduct.map_tmul, piTensor_tmul, chenPartial_one, TensorProduct.tmul_zero,
      map_zero, piHom_one, piHom_chenFrac_ofLists, mzvShiftTensor_tmul_mzvVec_left,
      mzvDelta_one_elem]
  · simp only [TensorProduct.map_tmul, piTensor_tmul, piHom_chenFrac_ofLists,
      mzvShiftTensor_tmul_mzvVec_left, indexDepth_eq_length, hleft s]
    congr 1
    by_cases hik : i.val ≤ s.length
    · have hv : ℓ i ∉ varsShift ℓ s.length t.length := by
        rw [varsShift, List.mem_ofFn]
        rintro ⟨r, hr⟩
        have h := congrArg PNat.val (ℓ.injective hr)
        simp only [Nat.succPNat_coe] at h
        omega
      have hnot : ℓ i ∉ (ChenIdx.ofLists t (varsShift ℓ s.length t.length)
          (varsShift_length ℓ s.length t.length).symm
          (varsShift_nodup ℓ s.length t.length)).varFinset := by
        rw [ChenIdx.varFinset_ofLists, List.mem_toFinset]; exact hv
      rw [chenPartial_chenFrac_of_notMem hnot, piHom_zero,
        mzvDelta_of_nonpos (by omega), LinearMap.zero_apply]
    · have hi_gt : s.length < i.val := Nat.lt_of_not_ge hik
      let ℓ' : ℕ+ ↪ ℕ+ :=
        { toFun := fun r ↦ ℓ (s.length + (r.val - 1)).succPNat
          inj' := fun a b hab ↦ by
            have ha := a.pos
            have hb := b.pos
            have h := congrArg PNat.val (ℓ.injective hab)
            simp only [Nat.succPNat_coe] at h
            exact PNat.eq (by omega) }
      let d : ℕ+ := ⟨i.val - s.length, by omega⟩
      have hpref : varsPrefix ℓ' t.length = varsShift ℓ s.length t.length := by
        apply List.ext_getElem (by simp)
        intro r hr₁ _
        simp only [varsPrefix, varsShift, List.getElem_ofFn]
        change ℓ (s.length + (r.succPNat.val - 1)).succPNat = ℓ (s.length + r).succPNat
        simp
      have hℓd : (ℓ' d).val = (ℓ i).val := congrArg (fun x ↦ (ℓ x).val)
        (PNat.eq (by simp only [d, PNat.mk_coe, Nat.succPNat_coe]; omega))
      have hsub : ((i.val : ℤ) - (s.length : ℤ)) = (d.val : ℤ) := by
        simp only [d, PNat.mk_coe]; omega
      rw [hsub, ← hℓd, chenFrac_ofLists_congr (varsShift_length ℓ s.length t.length).symm
          (varsShift_nodup ℓ s.length t.length) (varsPrefix_length ℓ' t.length).symm
          (varsPrefix_nodup ℓ' t.length) rfl hpref.symm,
        piHom_chenPartial_emb ℓ' t d, piHom_chenFrac_ofLists]

private noncomputable def chenVarListSubmodule (xs : List ℕ+) (hnodup : xs.Nodup) :
    Submodule ℚ ChenFractionSpace :=
  Submodule.span ℚ
    {f | ∃ (t : List ℕ+) (ht : t.length = xs.length),
      f = chenFrac (ChenIdx.ofLists t xs ht hnodup)}

private lemma chenFrac_ofLists_mem_chenVarListSubmodule (t xs : List ℕ+)
    (ht : t.length = xs.length) (hnodup : xs.Nodup) :
    chenFrac (ChenIdx.ofLists t xs ht hnodup) ∈ chenVarListSubmodule xs hnodup :=
  Submodule.subset_span ⟨t, ht, rfl⟩

private lemma chenPartial_mem_chenVarListSubmodule (k : ℕ) (xs : List ℕ+) (hnodup : xs.Nodup)
    {x : ChenFractionSpace} (hx : x ∈ chenVarListSubmodule xs hnodup) :
    chenPartial k x ∈ chenVarListSubmodule xs hnodup := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun q _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hx
  rintro _ ⟨t, ht, rfl⟩
  by_cases hk : 0 < k
  · let kp : ℕ+ := ⟨k, hk⟩
    by_cases hmem : kp ∈ (ChenIdx.ofLists t xs ht hnodup).varFinset
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ChenIdx.mem_varFinset_iff.mp hmem)
      let r : Fin (ChenIdx.ofLists t xs ht hnodup).entries.length := ⟨m, by simpa using hm⟩
      have hr : ((ChenIdx.ofLists t xs ht hnodup).entries[r]).2.val = k := by
        have h2 : ((ChenIdx.ofLists t xs ht hnodup).entries[r]).2 = kp := by simpa [r] using hget
        exact congrArg PNat.val h2
      rw [← hr, chenPartial_chenFrac_of_eq]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs
      · let j' : Fin t.length := ⟨j.val, by simpa [ChenIdx.ofLists_entries, ht] using j.isLt⟩
        rw [show (ChenIdx.ofLists t xs ht hnodup).incExp j =
              (ChenIdx.ofLists t xs ht hnodup).incExp
                ⟨j'.val, by simp [ChenIdx.ofLists_entries, ← ht]⟩ from rfl,
          ChenIdx.incExp_ofLists t xs ht hnodup j']
        exact Submodule.smul_mem _ _ (chenFrac_ofLists_mem_chenVarListSubmodule _ xs _ hnodup)
      · exact Submodule.zero_mem _
    · change chenPartial kp.val _ ∈ _; rw [chenPartial_chenFrac_of_notMem hmem]; simp
  · simp [Nat.eq_zero_of_not_pos hk]

private lemma chenDiffDeriv_mem_chenVarListSubmodule (i j : ℕ) (xs : List ℕ+) (hnodup : xs.Nodup)
    {x : ChenFractionSpace} (hx : x ∈ chenVarListSubmodule xs hnodup) :
    chenDiffDeriv i j x ∈ chenVarListSubmodule xs hnodup := by
  rw [chenDiffDeriv_apply]
  exact Submodule.sub_mem _ (chenPartial_mem_chenVarListSubmodule i xs hnodup hx)
    (chenPartial_mem_chenVarListSubmodule j xs hnodup hx)

private noncomputable def chenDecompStdSubmodule (k : ℕ) :
    Submodule ℚ (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :=
  ∑ j ∈ Finset.range (k + 1),
    LinearMap.range (TensorProduct.map
      (chenVarListSubmodule (stdVars j) (stdVars_nodup j)).subtype
      (chenVarListSubmodule (shiftedVars j (k - j)) (shiftedVars_nodup j (k - j))).subtype)

private lemma chenDiffStep_mem_chenDecompStdSubmodule (a b k : ℕ)
    {z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace} (hz : z ∈ chenDecompStdSubmodule k) :
    chenDiffStep a b z ∈ chenDecompStdSubmodule k := by
  have hle : chenDecompStdSubmodule k ≤ (chenDecompStdSubmodule k).comap (chenDiffStep a b) := by
    refine finset_sum_submodule_le fun j hj ↦ ?_
    rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap]
    induction t using TensorProduct.inductionOn with
    | add u v ihu ihv => simp only [map_add]; exact Submodule.add_mem _ ihu ihv
    | tmul u v =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, chenDiffStep_tmul]
      let hmem : ∀ (a' : chenVarListSubmodule (stdVars j) (stdVars_nodup j))
          (b' : chenVarListSubmodule (shiftedVars j (k - j)) (shiftedVars_nodup j (k - j))),
          a'.1 ⊗ₜ[ℚ] b'.1 ∈ chenDecompStdSubmodule k := fun a' b' ↦
        Finset.single_le_sum (f := fun r ↦ LinearMap.range (TensorProduct.map
            (chenVarListSubmodule (stdVars r) (stdVars_nodup r)).subtype
            (chenVarListSubmodule (shiftedVars r (k - r))
              (shiftedVars_nodup r (k - r))).subtype))
          (fun _ _ ↦ bot_le) hj ⟨a' ⊗ₜ[ℚ] b', rfl⟩
      exact Submodule.add_mem _
        (hmem u ⟨chenDiffDeriv a b v.1, chenDiffDeriv_mem_chenVarListSubmodule a b _ _ v.2⟩)
        (hmem ⟨chenDiffDeriv a b u.1, chenDiffDeriv_mem_chenVarListSubmodule a b _ _ u.2⟩ v)
  exact hle hz

private lemma map_snd_zip_of_length_eq' {α β : Type*} :
    ∀ (s : List α) (xs : List β), s.length = xs.length → (List.zip s xs).map Prod.snd = xs
  | [], [], _ => rfl
  | _ :: s, x :: xs, h =>
    congrArg (x :: ·) (map_snd_zip_of_length_eq' s xs (Nat.succ.inj h))

private lemma chenCoprod_stdVars_mem_chenDecompStdSubmodule :
    ∀ (idx : ChenIdx), idx.entries.map Prod.snd = stdVars idx.depth →
      chenCoprod (chenFrac idx) ∈ chenDecompStdSubmodule idx.depth := by
  refine chenIdx_weight_rec'
    (P := fun idx ↦ idx.entries.map Prod.snd = stdVars idx.depth →
      chenCoprod (chenFrac idx) ∈ chenDecompStdSubmodule idx.depth)
    (fun xs hnodup hxs ↦ ?_) (fun idx r ih hinc ↦ ?_)
  · rw [ChenIdx.unitOfVars_depth, ChenIdx.unitOfVars_entries,
      map_snd_zip_of_length_eq' _ _ (by simp)] at hxs
    rw [ChenIdx.unitOfVars_depth, chenCoprod_chenFrac_unit]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_le : j ≤ xs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : xs.take j = stdVars j := by rw [hxs, stdVars_take _ _ hj_le]
    have h2 : xs.drop j = shiftedVars j (xs.length - j) := by
      conv_lhs => rw [hxs]
      exact stdVars_drop _ _ hj_le
    have hm1 : chenFrac (ChenIdx.unitOfVars (xs.take j)
          (hnodup.sublist (List.take_sublist j xs))) ∈
        chenVarListSubmodule (stdVars j) (stdVars_nodup j) := by
      rw [chenFrac_unitOfVars_congr' _ (stdVars_nodup j) h1, ChenIdx.unitOfVars_def]
      exact chenFrac_ofLists_mem_chenVarListSubmodule (List.replicate (stdVars j).length 1)
        (stdVars j) (by simp) (stdVars_nodup j)
    have hm2 : chenFrac (ChenIdx.unitOfVars (xs.drop j)
          (hnodup.sublist (List.drop_sublist j xs))) ∈
        chenVarListSubmodule (shiftedVars j (xs.length - j))
          (shiftedVars_nodup j (xs.length - j)) := by
      rw [chenFrac_unitOfVars_congr' _ (shiftedVars_nodup j (xs.length - j)) h2,
        ChenIdx.unitOfVars_def]
      exact chenFrac_ofLists_mem_chenVarListSubmodule
        (List.replicate (shiftedVars j (xs.length - j)).length 1)
        (shiftedVars j (xs.length - j)) (by simp)
        (shiftedVars_nodup j (xs.length - j))
    refine Finset.single_le_sum (f := fun r ↦ LinearMap.range (TensorProduct.map
        (chenVarListSubmodule (stdVars r) (stdVars_nodup r)).subtype
        (chenVarListSubmodule (shiftedVars r (xs.length - r))
          (shiftedVars_nodup r (xs.length - r))).subtype))
      (fun _ _ ↦ bot_le) hj ?_
    exact ⟨⟨_, hm1⟩ ⊗ₜ[ℚ] ⟨_, hm2⟩, rfl⟩
  · rw [ChenIdx.incExp_entries_map_snd, ChenIdx.incExp_depth] at hinc
    rw [chenCoprod_chenFrac_incExp, ChenIdx.incExp_depth]
    exact Submodule.smul_mem _ _ (chenDiffStep_mem_chenDecompStdSubmodule _ _ _ (ih hinc))

private lemma piTensor_chenTensorMapSum_chenPartial_of_mem_decomp (k : ℕ) (i : ℕ+)
    {z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace} (hz : z ∈ chenDecompStdSubmodule k) :
    piTensor (chenTensorMapSum (chenPartial i.val) z) =
      mzvCoprodStep mzvDelta (i.val : ℤ) (piTensor z) := by
  have hle : chenDecompStdSubmodule k ≤
      LinearMap.eqLocus (piTensor ∘ₗ chenTensorMapSum (chenPartial i.val))
        (mzvCoprodStep mzvDelta (i.val : ℤ) ∘ₗ piTensor) := by
    refine finset_sum_submodule_le fun j hj ↦ ?_
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_eqLocus]
    induction t using TensorProduct.inductionOn with
    | add u v ihu ihv =>
      simp only [map_add, LinearMap.comp_apply] at ihu ihv ⊢
      rw [ihu, ihv]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.comp_apply]
      have hu := u.2
      have hv := v.2
      change piTensor (chenTensorMapSum (chenPartial i.val) (u.1 ⊗ₜ[ℚ] v.1)) =
        mzvCoprodStep mzvDelta (i.val : ℤ) (piTensor (u.1 ⊗ₜ[ℚ] v.1))
      refine Submodule.span_induction (p := fun a _ ↦
        piTensor (chenTensorMapSum (chenPartial i.val) (a ⊗ₜ[ℚ] v.1)) =
          mzvCoprodStep mzvDelta (i.val : ℤ) (piTensor (a ⊗ₜ[ℚ] v.1))) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by simp only [TensorProduct.add_tmul, map_add, ha, hb])
        (fun q _ _ ha ↦ by
          rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, ha]) hu
      rintro _ ⟨s₁, hs₁, rfl⟩
      refine Submodule.span_induction (p := fun b _ ↦
        piTensor (chenTensorMapSum (chenPartial i.val)
          (chenFrac (ChenIdx.ofLists s₁ (stdVars j) hs₁ (stdVars_nodup j)) ⊗ₜ[ℚ] b)) =
          mzvCoprodStep mzvDelta (i.val : ℤ) (piTensor
            (chenFrac (ChenIdx.ofLists s₁ (stdVars j) hs₁ (stdVars_nodup j)) ⊗ₜ[ℚ] b)))
        ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by simp only [TensorProduct.tmul_add, map_add, ha, hb])
        (fun q _ _ ha ↦ by simp only [TensorProduct.tmul_smul, map_smul, ha]) hv
      rintro _ ⟨s₂, hs₂, rfl⟩
      rw [chenTensorMapSum_tmul, map_add, piTensor_tmul, piTensor_tmul, piTensor_tmul,
        piHom_chenFrac_ofLists, piHom_chenFrac_ofLists,
        mzvCoprodStep_tmul_mzvVec_left, indexDepth_eq_length, hs₁, stdVars_length]
      have hleft :
          piHom (chenPartial i.val (chenFrac (ChenIdx.ofLists s₁ (stdVars j) hs₁
              (stdVars_nodup j)))) =
            mzvDelta (i.val : ℤ) (mzvVec s₁) := by
        let ℓ : ℕ+ ↪ ℕ+ := Function.Embedding.refl ℕ+
        have hpref : varsPrefix ℓ s₁.length = stdVars j := by
          simp [varsPrefix, stdVars_def, ℓ, hs₁]
        have h1 := piHom_chenPartial_emb ℓ s₁ i
        simp only [ℓ, Function.Embedding.refl_apply] at h1
        rw [(chenFrac_ofLists_congr (by simp) (varsPrefix_nodup ℓ s₁.length) hs₁
            (stdVars_nodup j) rfl hpref).symm, h1, piHom_chenFrac_ofLists]
      have hright :
          piHom (chenPartial i.val (chenFrac (ChenIdx.ofLists s₂ (shiftedVars j (k - j)) hs₂
              (shiftedVars_nodup j (k - j))))) =
            mzvDelta ((i.val : ℤ) - (j : ℤ)) (mzvVec s₂) := by
        have hmem_shifted : i ∈ shiftedVars j (k - j) → j < i.val ∧ i.val ≤ k := by
          rw [shiftedVars_def, List.mem_ofFn]
          rintro ⟨r, hr⟩
          have h := congrArg PNat.val hr
          simp only [Nat.succPNat_coe] at h
          omega
        by_cases hij : i.val ≤ j
        · have hnot : i ∉ (ChenIdx.ofLists s₂ (shiftedVars j (k - j)) hs₂
              (shiftedVars_nodup j (k - j))).varFinset := by
            rw [ChenIdx.varFinset_ofLists, List.mem_toFinset]
            exact fun h ↦ absurd (hmem_shifted h).1 (by omega)
          rw [chenPartial_chenFrac_of_notMem hnot, piHom_zero,
            mzvDelta_of_nonpos (by omega), LinearMap.zero_apply]
        · by_cases hik : i.val ≤ k
          · have hle_s₂ : i.val - j ≤ s₂.length := by rw [hs₂, shiftedVars_length]; omega
            have hget : ((shiftedVars j (k - j))[i.val - j - 1]'(by simp; omega)).val =
                i.val := by rw [shiftedVars_getElem]; omega
            have hL := piHom_chenPartial_ofLists_le s₂ (shiftedVars j (k - j)) hs₂
              (shiftedVars_nodup j (k - j)) (by omega) hle_s₂
            rw [hget] at hL
            rw [hL, piHom_chenFrac_ofLists]
            congr 2; omega
          · have hv_not : i ∉ shiftedVars j (k - j) := fun h ↦ absurd (hmem_shifted h).2 hik
            have hgt : s₂.length < i.val - j := by rw [hs₂, shiftedVars_length]; omega
            rw [piHom_chenPartial_ofLists_gt s₂ (shiftedVars j (k - j)) hs₂
              (shiftedVars_nodup j (k - j)) hgt hv_not, piHom_chenFrac_ofLists]
            congr 2; omega
      rw [hleft, hright, add_comm]
  exact LinearMap.mem_eqLocus.mp (hle hz)

/-- Lemma 4.11 (`lem:deltacommuteDeltage1`, `L1428–1456`):
for every $i \in \mathbb{N}_+$, $\delta_i$ is a shifted coderivation for `descCoprod`:
$$\Delta' \circ \delta_i = (\mathrm{id} \mathbin{\text{\textcircled{s}}} \delta_i +
\delta_i \otimes \mathrm{id}) \circ \Delta'.$$ -/
theorem descCoprod_comp_mzvDelta (i : ℕ) (hi : 1 ≤ i) :
    descCoprod ∘ₗ mzvDelta (i : ℤ) =
      mzvCoprodStep mzvDelta (i : ℤ) ∘ₗ descCoprod := by
  let ip : ℕ+ := ⟨i, hi⟩
  apply mzvBasis.ext; intro s
  simp only [LinearMap.comp_apply, mzvBasis_apply]
  let xs := stdVars s.length
  let idx := ChenIdx.ofLists s xs (stdVars_length s.length).symm (stdVars_nodup s.length)
  let ℓ : ℕ+ ↪ ℕ+ := Function.Embedding.refl ℕ+
  have hpref : varsPrefix ℓ s.length = xs := by simp [varsPrefix, xs, stdVars_def, ℓ]
  have hpi_der : mzvDelta (i : ℤ) (mzvVec s) = piHom (chenPartial ip.val (chenFrac idx)) := by
    have h1 := piHom_chenPartial_emb ℓ s ip
    rw [piHom_chenFrac_ofLists] at h1
    have hidx_eq : chenFrac (ChenIdx.ofLists s (varsPrefix ℓ s.length)
        (varsPrefix_length ℓ s.length).symm (varsPrefix_nodup ℓ s.length)) = chenFrac idx :=
      chenFrac_ofLists_congr (by simp) (varsPrefix_nodup ℓ s.length)
        (stdVars_length s.length).symm (stdVars_nodup s.length) rfl hpref
    rw [hidx_eq] at h1
    exact h1.symm
  have hidx_snd : idx.entries.map Prod.snd = stdVars idx.depth := by
    rw [ChenIdx.depth_ofLists, ChenIdx.ofLists_entries,
      map_snd_zip_of_length_eq' _ _ (by simp [xs])]
  have hmem : chenCoprod (chenFrac idx) ∈ chenDecompStdSubmodule idx.depth :=
    chenCoprod_stdVars_mem_chenDecompStdSubmodule idx hidx_snd
  rw [hpi_der, descCoprod_piHom_apply, chenCoprod_chenPartial_apply,
    piTensor_chenTensorMapSum_chenPartial_of_mem_decomp idx.depth ip hmem,
    descCoprod_mzvVec s xs (stdVars_length s.length).symm (stdVars_nodup s.length)]
  rfl

/-- Pointwise shifted coderivation identity for `descCoprod` (`lem:deltacommuteDeltage1`). -/
theorem descCoprod_mzvDelta_apply (i : ℕ) (hi : 1 ≤ i) (x : MzvShuffleAlgebra) :
    descCoprod (mzvDelta (i : ℤ) x) = mzvCoprodStep mzvDelta (i : ℤ) (descCoprod x) :=
  DFunLike.congr_fun (descCoprod_comp_mzvDelta i hi) x

/-- Base-depth formula $\Delta'([\{1\}^k]) = \sum_{j=0}^k [\{1\}^j] \otimes [\{1\}^{k-j}]$. -/
theorem descCoprod_replicate_one (k : ℕ) :
    descCoprod (mzvVec (List.replicate k 1)) =
      ∑ j ∈ Finset.range (k + 1),
        mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1) := by
  rw [descCoprod_mzvVec (List.replicate k 1) (stdVars k) (by simp) (stdVars_nodup k),
    show ChenIdx.ofLists (List.replicate k 1) (stdVars k) (by simp) (stdVars_nodup k) =
      ChenIdx.unitOfVars (stdVars k) (stdVars_nodup k) by
      ext1; simp [ChenIdx.unitOfVars_def, ChenIdx.ofLists_entries],
    chenCoprod_chenFrac_unit, stdVars_length, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [piTensor_tmul, ChenIdx.unitOfVars_def, ChenIdx.unitOfVars_def,
    piHom_chenFrac_ofLists, piHom_chenFrac_ofLists, List.length_take_of_le (by simp [hjk]),
    List.length_drop, stdVars_length]

/-- **Proposition 4.12 (`p:copcompatible`, `L1459–1466`)**:
the descended coproduct `descCoprod` equals the recursively defined coproduct `recCoprod`. -/
theorem descCoprod_eq_recCoprod : descCoprod = recCoprod :=
  recCoprod_eq_of_coderiv_delta descCoprod descCoprod_replicate_one descCoprod_comp_mzvDelta

theorem descCoprod_apply_eq_recCoprod (x : MzvShuffleAlgebra) :
    descCoprod x = recCoprod x :=
  DFunLike.congr_fun descCoprod_eq_recCoprod x

/-- Coassociativity of the recursive coproduct `recCoprod`. -/
theorem recCoprod_coassoc :
    ↑(TensorProduct.assoc ℚ MzvShuffleAlgebra MzvShuffleAlgebra MzvShuffleAlgebra) ∘ₗ
        LinearMap.rTensor MzvShuffleAlgebra recCoprod ∘ₗ recCoprod =
      LinearMap.lTensor MzvShuffleAlgebra recCoprod ∘ₗ recCoprod := by
  simpa only [← descCoprod_eq_recCoprod] using descCoprod_coassoc

/-- Right counitality $(\varepsilon_{\ge 1} \otimes \mathrm{id}) \circ \Delta_{\ge 1} =
1 \otimes \mathrm{id}$. -/
theorem rTensor_mzvCounit_comp_recCoprod :
    LinearMap.rTensor MzvShuffleAlgebra mzvCounit ∘ₗ recCoprod =
      (TensorProduct.mk ℚ ℚ MzvShuffleAlgebra) 1 := by
  simpa only [← descCoprod_eq_recCoprod] using rTensor_mzvCounit_comp_descCoprod

/-- Left counitality $(\mathrm{id} \otimes \varepsilon_{\ge 1}) \circ \Delta_{\ge 1} =
\mathrm{id} \otimes 1$. -/
theorem lTensor_mzvCounit_comp_recCoprod :
    LinearMap.lTensor MzvShuffleAlgebra mzvCounit ∘ₗ recCoprod =
      (TensorProduct.mk ℚ MzvShuffleAlgebra ℚ).flip 1 := by
  simpa only [← descCoprod_eq_recCoprod] using lTensor_mzvCounit_comp_descCoprod

/-- Multiplicativity of the recursive coproduct `recCoprod`. -/
theorem recCoprod_mul (x y : MzvShuffleAlgebra) :
    recCoprod (x * y) = recCoprod x * recCoprod y := by
  simpa only [← descCoprod_eq_recCoprod] using descCoprod_mul x y

/-- Non-instance `Coalgebra` structure on `MzvShuffleAlgebra` with the recursive coproduct
`recCoprod` and counit `mzvCounit`. -/
@[expose, instance_reducible]
noncomputable def recCoalgebraMzvShuffleAlgebra : Coalgebra ℚ MzvShuffleAlgebra where
  comul := recCoprod
  counit := mzvCounit
  coassoc := recCoprod_coassoc
  rTensor_counit_comp_comul := rTensor_mzvCounit_comp_recCoprod
  lTensor_counit_comp_comul := lTensor_mzvCounit_comp_recCoprod

/-- Non-instance `Bialgebra` structure on `MzvShuffleAlgebra` with the recursive coproduct
`recCoprod` (`p:copcompatible`, `thm:shuhopf` `(i:shuhopf2)`). -/
@[expose, instance_reducible]
noncomputable def recBialgebraMzvShuffleAlgebra : Bialgebra ℚ MzvShuffleAlgebra :=
  @Bialgebra.mk' ℚ MzvShuffleAlgebra _ _ _ recCoalgebraMzvShuffleAlgebra mzvCounit_one
    (fun {a b} ↦ mzvCounit_mul a b)
    (by change recCoprod 1 = 1; rw [recCoprod_one, ← Algebra.TensorProduct.one_def])
    (fun {a b} ↦ recCoprod_mul a b)

/-- Connected `ℕ`-graded witness for `recBialgebraMzvShuffleAlgebra` by `mzvWeightSubmodule`. -/
theorem recIsConnectedGradedMzvShuffleAlgebra :
    @Bialgebra.IsConnectedGraded ℚ MzvShuffleAlgebra _ _ recBialgebraMzvShuffleAlgebra
      mzvWeightSubmodule mzvWeight_gradedAlgebra :=
  @Bialgebra.IsConnectedGraded.mk ℚ MzvShuffleAlgebra _ _ recBialgebraMzvShuffleAlgebra
    mzvWeightSubmodule mzvWeight_gradedAlgebra
    instIsConnectedGradedMzvWeight.grade_zero_le_range
    (fun _ hn _ hx ↦ mzvCounit_eq_zero_of_mem_mzvWeightSubmodule hn hx)
    (fun _ _ hx ↦ by
      change recCoprod _ ∈ _
      rw [← descCoprod_eq_recCoprod]
      exact descCoprod_mem_antidiagonal hx)

/-- Non-instance `HopfAlgebra` structure on `MzvShuffleAlgebra` with the recursive coproduct
`recCoprod` (`p:copcompatible`, `thm:shuhopf` `(i:shuhopf2)`). -/
@[expose, instance_reducible]
noncomputable def recHopfAlgebraMzvShuffleAlgebra : HopfAlgebra ℚ MzvShuffleAlgebra :=
  @Bialgebra.hopfAlgebraOfConnectedGraded ℚ MzvShuffleAlgebra _ _ recBialgebraMzvShuffleAlgebra
    mzvWeightSubmodule mzvWeight_gradedAlgebra recIsConnectedGradedMzvShuffleAlgebra

/-- **Theorem 2.5(ii) and Proposition 4.12 (`thm:shuhopf` `(i:shuhopf2)`, `p:copcompatible`)**:
the quintuple `(MzvShuffleAlgebra, *, 1, recCoprod, mzvCounit)` coincides with the descended
bialgebra `(MzvShuffleAlgebra, *, 1, descCoprod, mzvCounit)` and is a connected `ℕ`-graded
bialgebra and hence a Hopf algebra over `ℚ`. -/
theorem mzvShuffle_recCoprod_hopf_theorem :
    descCoprod = recCoprod ∧
      @Bialgebra.IsConnectedGraded ℚ MzvShuffleAlgebra _ _ recBialgebraMzvShuffleAlgebra
        mzvWeightSubmodule mzvWeight_gradedAlgebra ∧
      @Coalgebra.comul ℚ MzvShuffleAlgebra _ _ _
        recHopfAlgebraMzvShuffleAlgebra.toCoalgebra.toCoalgebraStruct = recCoprod ∧
      @Coalgebra.counit ℚ MzvShuffleAlgebra _ _ _
        recHopfAlgebraMzvShuffleAlgebra.toCoalgebra.toCoalgebraStruct = mzvCounit :=
  ⟨descCoprod_eq_recCoprod, recIsConnectedGradedMzvShuffleAlgebra, rfl, rfl⟩

end Papers.arxiv_2401_01372
