module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_16259.EquivClassesCompat

/-!
# Groupoid Action $\mathbb{F}$ and Graded Poset Structure on $[X \times \mathbb{Z}]$

This module formalizes Theorem `\ref{shg}` (Subsection 2.4) and Subsection 2.5 of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **Groupoid action $\mathbb{F} : \mathfrak{T}_{\mathrm{iso}} \to
   \mathcal{S}[X \times \mathbb{Z}]$**
   (Theorem `\ref{shg}`, `\eqref{sy1}`, `\eqref{dyx}`):
   the domain $\mathcal{X}_r \subseteq [X \times \mathbb{Z}]$ (`equivClassDomain`), the
   well-defined step bijection `equivClassStep`, and the groupoid action `equivClassAction`.
2. **Graded poset structure on $[X \times \mathbb{Z}]$** (Subsection 2.5 `\label{gax}`):
   the positive-morphism reachability order `EquivClassLe`, Lemma `\ref{wxt}`, and the
   Archimedean property (Corollary `\ref{xxt}`).

## Main declarations

- `Papers.arxiv_2412_16259.equivClassDomain`, `Papers.arxiv_2412_16259.equivClassStep`,
  `Papers.arxiv_2412_16259.equivClassStep_rowIns_eq`,
  `Papers.arxiv_2412_16259.equivClassStep_colIns_eq`,
  `Papers.arxiv_2412_16259.equivClassAction` (Theorem `\ref{shg}`).
- `Papers.arxiv_2412_16259.EquivClassLe`,
  `Papers.arxiv_2412_16259.equivClassStep_pos_quotDeg`,
  `Papers.arxiv_2412_16259.equivClassLe_antisymm`,
  `Papers.arxiv_2412_16259.equivClassPartialOrder`,
  `Papers.arxiv_2412_16259.equivClassLe_add_m`,
  `Papers.arxiv_2412_16259.equivClassLe_add_n` (Lemma `\ref{wxt}`),
  `Papers.arxiv_2412_16259.equivClassLe_archimedean` (Corollary `\ref{xxt}`).

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 2.4 `\label{itr3}`,
  Theorem `\ref{shg}`, Subsection 2.5 `\label{gax}`, Lemma `\ref{wxt}`, Corollary `\ref{xxt}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section GroupoidActionF

/-- Domain $\mathcal{X}_r \subseteq [X \times \mathbb{Z}]$ of equivalence classes admitting a
representative $(\lambda, i n + j m)$ with $\lambda \in X_{\eta^i \nu^j r}$. -/
def equivClassDomain {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (r : IsoRoot n m) : Set (PartIntQuot n m hn hm) :=
  { q | ∃ (lam : RectPartition n m) (i j : ℤ),
      q = mkPartIntClass hn hm lam (i * n + j * m) ∧
        lam ∈ cornerDomain (rotRoot hn hm i j r) }

/-- Step map $\mathbb{F}(\rho_r)$ on $[X \times \mathbb{Z}]$, applying `cornerStep` at the
rotated root $\eta^i \nu^j r$ on $\mathcal{X}_r$ (independent of representative when
$\gcd(n, m) = 1$ by `equivClassStep_mk`) and the identity outside $\mathcal{X}_r$. -/
noncomputable def equivClassStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (r : IsoRoot n m) (q : PartIntQuot n m hn hm) : PartIntQuot n m hn hm := by
  classical
  exact if hq : q ∈ equivClassDomain hn hm r then
    let lam := Classical.choose hq
    let i := Classical.choose (Classical.choose_spec hq)
    let j := Classical.choose (Classical.choose_spec (Classical.choose_spec hq))
    mkPartIntClass hn hm (cornerStep (rotRoot hn hm i j r) lam) (i * n + j * m)
  else
    q

theorem equivClassStep_mk {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r : IsoRoot n m}
    {lam : RectPartition n m} {i j : ℤ}
    (h : lam ∈ cornerDomain (rotRoot hn hm i j r)) :
    equivClassStep hn hm r (mkPartIntClass hn hm lam (i * n + j * m)) =
      mkPartIntClass hn hm (cornerStep (rotRoot hn hm i j r) lam) (i * n + j * m) := by
  classical
  have hq : mkPartIntClass hn hm lam (i * n + j * m) ∈ equivClassDomain hn hm r :=
    ⟨lam, i, j, rfl, h⟩
  dsimp only [equivClassStep]
  simp only [hq, ↓reduceDIte]
  set lam₀ := Classical.choose hq
  set i₀ := Classical.choose (Classical.choose_spec hq)
  set j₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hq))
  obtain ⟨heq_q, hlam₀⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hq))
  have hrel : PartIntRel hn hm (lam₀, i₀ * n + j₀ * m) (lam, i * n + j * m) :=
    partIntRel_of_mk_eq hn hm heq_q.symm
  exact Quot.sound (outerCorner_cycle_compat hn hm hcop hrel hlam₀ h)

theorem equivClassStep_mem {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r : IsoRoot n m} {q : PartIntQuot n m hn hm}
    (hq : q ∈ equivClassDomain hn hm r) :
    equivClassStep hn hm r q ∈ equivClassDomain hn hm r.negate := by
  rcases hq with ⟨lam, i, j, rfl, hlam⟩
  rw [equivClassStep_mk hn hm hcop hlam]
  refine ⟨cornerStep (rotRoot hn hm i j r) lam, i, j, rfl, ?_⟩
  rw [← rotRoot_negate]
  exact cornerStep_mem hlam

theorem equivClassStep_negate_self {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r : IsoRoot n m} {q : PartIntQuot n m hn hm}
    (hq : q ∈ equivClassDomain hn hm r) :
    equivClassStep hn hm r.negate (equivClassStep hn hm r q) = q := by
  rcases hq with ⟨lam, i, j, rfl, hlam⟩
  rw [equivClassStep_mk hn hm hcop hlam]
  have hmem : cornerStep (rotRoot hn hm i j r) lam ∈
      cornerDomain (rotRoot hn hm i j r.negate) := by
    rw [← rotRoot_negate]
    exact cornerStep_mem hlam
  rw [equivClassStep_mk hn hm hcop hmem]
  have hstep_eq : cornerStep (rotRoot hn hm i j r.negate)
      (cornerStep (rotRoot hn hm i j r) lam) = lam := by
    have hneg : rotRoot hn hm i j r.negate = (rotRoot hn hm i j r).negate :=
      (rotRoot_negate hn hm i j r).symm
    rw [hneg]
    exact cornerStep_negate_self hlam
  rw [hstep_eq]

/-- When $\gcd(n, m) = 1$, the groupoid action
$\mathbb{F} : \mathfrak{T}_{\mathrm{iso}} \to \mathcal{S}[X \times \mathbb{Z}]$
on equivalence classes in $[X \times \mathbb{Z}]$. -/
noncomputable def equivClassAction {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) : SymmGroupoidAction (IsoRoot n m) (PartIntQuot n m hn hm) where
  obj r := ⟨equivClassDomain hn hm r⟩
  map {r s} f :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨if f.1 then equivClassStep hn hm r x.1 else x.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact x.2
              · exact equivClassStep_mem hn hm hcop x.2⟩
          invFun := fun y ↦
            ⟨if f.1 then equivClassStep hn hm s y.1 else y.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact y.2
              · simpa [IsoRoot.negate_negate] using equivClassStep_mem hn hm hcop y.2⟩
          left_inv := fun x ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · exact equivClassStep_negate_self hn hm hcop x.2
          right_inv := fun y ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · have hy : y.1 ∈ equivClassDomain hn hm r.negate := y.2
              simpa [IsoRoot.negate_negate] using equivClassStep_negate_self hn hm hcop hy } }
  map_id r := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id, symmHomApply_def]
    rfl
  map_comp {r s t} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases f with ⟨b₁, rfl⟩
    rcases g with ⟨b₂, rfl⟩
    cases b₁ <;> cases b₂
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      change (if (true ^^ true) = true then equivClassStep hn hm r x.1 else x.1) =
        equivClassStep hn hm r.negate (equivClassStep hn hm r x.1)
      simp [equivClassStep_negate_self hn hm hcop x.2]

@[simp]
theorem equivClassAction_obj {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (r : IsoRoot n m) :
    ((equivClassAction hn hm hcop).obj r).carrier = equivClassDomain hn hm r := rfl

theorem equivClassAction_map_apply {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r s : IsoRoot n m} (f : r ⟶ s)
    (x : ↥((equivClassAction hn hm hcop).obj r).carrier) :
    (symmHomApply ((equivClassAction hn hm hcop).map f) x).1 =
      if f.1 then equivClassStep hn hm r x.1 else x.1 := by
  rw [symmHomApply_def]
  rfl

private theorem rotRoot_add_one_right {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (r : IsoRoot n m) :
    rotRoot hn hm i (j + 1) r = nuRootPerm hn (rotRoot hn hm i j r) := by
  simp only [rotRoot_def]
  have hnu : (nuRootPerm (m := m) hn ^ (j + 1)) r =
      nuRootPerm hn ((nuRootPerm (m := m) hn ^ j) r) := by
    rw [add_comm j 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hcomm : ∀ (a : ℤ) (x : IsoRoot n m),
      (etaRootPerm (n := n) hm ^ a) (nuRootPerm hn x) =
        nuRootPerm hn ((etaRootPerm (n := n) hm ^ a) x) := by
    intro a x
    have hc : Commute (etaRootPerm (n := n) hm ^ a) (nuRootPerm (m := m) hn) :=
      Commute.zpow_left (by ext y <;> rfl) a
    exact DFunLike.congr_fun hc x
  rw [hnu, hcomm]

private theorem rotRoot_add_one_left {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (r : IsoRoot n m) :
    rotRoot hn hm (i + 1) j r = etaRootPerm hm (rotRoot hn hm i j r) := by
  simp only [rotRoot_def, add_comm i 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- When $\gcd(n, m) = 1$, compatibility of `cornerStep` and `equivClassStep` across the
row-insertion equivalence $(\lambda^{+_\mathtt{r}}, in + jm) \sim (\lambda, in + (j + 1)m)$
under the non-boundary row condition $\mathrm{row} + 1 < n$ and outer-corner condition
`lam.IsOuterCorner (nuIdxInv hn row) col`. -/
theorem equivClassStep_rowIns_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {i j : ℤ} {r : IsoRoot n m} {row : Fin n} {col : Fin m}
    (hrot : rotRoot hn hm i j r = IsoRoot.pos row col) (hr : row.1 + 1 < n)
    {lam : RectPartition n m} (hempty : lam.IsRowEmpty hn)
    (hcorner : lam.IsOuterCorner (nuIdxInv hn row) col) :
    PartIntRel hn hm
      (cornerStep (rotRoot hn hm i j r) lam.rowIns, i * n + j * m)
      (cornerStep (rotRoot hn hm i (j + 1) r) lam, i * n + (j + 1) * m) ∧
    equivClassStep hn hm r (mkPartIntClass hn hm lam.rowIns (i * n + j * m)) =
      equivClassStep hn hm r (mkPartIntClass hn hm lam (i * n + (j + 1) * m)) := by
  obtain ⟨houter', hempty', hcomm⟩ := rowIns_outerCorner hn hempty hr hcorner
  have hrot1 : rotRoot hn hm i (j + 1) r = IsoRoot.pos (nuIdxInv hn row) col := by
    rw [rotRoot_add_one_right, hrot, nuRootPerm_def]
    simp only [IsoRoot.pos_def]
  have hrel : PartIntRel hn hm
      (cornerStep (rotRoot hn hm i j r) lam.rowIns, i * n + j * m)
      (cornerStep (rotRoot hn hm i (j + 1) r) lam, i * n + (j + 1) * m) := by
    rw [hrot, hrot1]
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte, hcomm]
    have hp := partIntRel_rowIns hn hm hempty' (i * n + (j + 1) * m)
    have hk : i * (n : ℤ) + (j + 1) * (m : ℤ) - (m : ℤ) = i * (n : ℤ) + j * (m : ℤ) := by ring
    rw [hk] at hp
    exact Relation.EqvGen.symm _ _ hp
  refine ⟨hrel, ?_⟩
  have hdom1 : lam.rowIns ∈ cornerDomain (rotRoot hn hm i j r) := by
    rw [hrot]
    simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
    exact houter'
  have hdom2 : lam ∈ cornerDomain (rotRoot hn hm i (j + 1) r) := by
    rw [hrot1]
    simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
    exact hcorner
  rw [equivClassStep_mk hn hm hcop hdom1, equivClassStep_mk hn hm hcop hdom2]
  exact Quot.sound hrel

/-- When $\gcd(n, m) = 1$, compatibility of `cornerStep` and `equivClassStep` across the
column-insertion equivalence $(\lambda^{+_\mathtt{c}}, in + jm) \sim (\lambda, (i + 1)n + jm)$
under the non-boundary column condition $0 < \mathrm{col}$ and outer-corner condition
`lam.IsOuterCorner row (etaIdxInv hm col)`. -/
theorem equivClassStep_colIns_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {i j : ℤ} {r : IsoRoot n m} {row : Fin n} {col : Fin m}
    (hrot : rotRoot hn hm i j r = IsoRoot.pos row col) (hs : 0 < col.1)
    {lam : RectPartition n m} (hempty : lam.IsColEmpty hm)
    (hcorner : lam.IsOuterCorner row (etaIdxInv hm col)) :
    PartIntRel hn hm
      (cornerStep (rotRoot hn hm i j r) lam.colIns, i * n + j * m)
      (cornerStep (rotRoot hn hm (i + 1) j r) lam, (i + 1) * n + j * m) ∧
    equivClassStep hn hm r (mkPartIntClass hn hm lam.colIns (i * n + j * m)) =
      equivClassStep hn hm r (mkPartIntClass hn hm lam ((i + 1) * n + j * m)) := by
  obtain ⟨houter', hempty', hcomm⟩ := colIns_outerCorner hn hm hempty hs hcorner
  have hrot1 : rotRoot hn hm (i + 1) j r = IsoRoot.pos row (etaIdxInv hm col) := by
    rw [rotRoot_add_one_left, hrot, etaRootPerm_def]
    simp only [IsoRoot.pos_def]
  have hrel : PartIntRel hn hm
      (cornerStep (rotRoot hn hm i j r) lam.colIns, i * n + j * m)
      (cornerStep (rotRoot hn hm (i + 1) j r) lam, (i + 1) * n + j * m) := by
    rw [hrot, hrot1]
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte, hcomm]
    have hp := partIntRel_colIns hn hm hempty' ((i + 1) * n + j * m)
    have hk : (i + 1) * (n : ℤ) + j * (m : ℤ) - (n : ℤ) = i * (n : ℤ) + j * (m : ℤ) := by ring
    rw [hk] at hp
    exact Relation.EqvGen.symm _ _ hp
  refine ⟨hrel, ?_⟩
  have hdom1 : lam.colIns ∈ cornerDomain (rotRoot hn hm i j r) := by
    rw [hrot]
    simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
    exact houter'
  have hdom2 : lam ∈ cornerDomain (rotRoot hn hm (i + 1) j r) := by
    rw [hrot1]
    simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
    exact hcorner
  rw [equivClassStep_mk hn hm hcop hdom1, equivClassStep_mk hn hm hcop hdom2]
  exact Quot.sound hrel

end GroupoidActionF

section GradedPoset

/-- Reachability order $[\mu, \ell] \le [\lambda, k]$ on $[X \times \mathbb{Z}]$ generated by
positive morphisms in $\mathfrak{T}_{\mathrm{iso}}$ acting via `equivClassAction` (for
$\gcd(n, m) = 1$). -/
def EquivClassLe {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (p q : PartIntQuot n m hn hm) : Prop :=
  Relation.ReflTransGen
    (fun a b ↦ ∃ (r : IsoRoot n m) (ha : a ∈ equivClassDomain hn hm r),
      r.isPos = true ∧
        b = (symmHomApply ((equivClassAction hn hm hcop).map (rhoMor r)) ⟨a, ha⟩).1)
    p q

theorem equivClassLe_refl {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (p : PartIntQuot n m hn hm) :
    EquivClassLe hn hm hcop p p :=
  Relation.ReflTransGen.refl

theorem equivClassLe_trans {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {p q r : PartIntQuot n m hn hm}
    (hpq : EquivClassLe hn hm hcop p q) (hqr : EquivClassLe hn hm hcop q r) :
    EquivClassLe hn hm hcop p r :=
  Relation.ReflTransGen.trans hpq hqr

/-- Positive-morphism steps increase the quotient degree `quotDeg` by `1`. -/
theorem equivClassStep_pos_quotDeg {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r : IsoRoot n m} (hr : r.isPos = true)
    {q : PartIntQuot n m hn hm} (hq : q ∈ equivClassDomain hn hm r) :
    quotDeg hn hm (equivClassStep hn hm r q) = quotDeg hn hm q + 1 := by
  classical
  dsimp only [equivClassStep]
  split_ifs
  let lam := Classical.choose hq
  let i := Classical.choose (Classical.choose_spec hq)
  let j := Classical.choose (Classical.choose_spec (Classical.choose_spec hq))
  have hspec :
      q = mkPartIntClass hn hm lam (i * (n : ℤ) + j * (m : ℤ)) ∧
        lam ∈ cornerDomain (rotRoot hn hm i j r) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hq))
  have hrhs :
      quotDeg hn hm q =
        quotDeg hn hm (mkPartIntClass hn hm lam (i * (n : ℤ) + j * (m : ℤ))) :=
    congrArg (quotDeg hn hm) hspec.1
  have hlam := hspec.2
  simp only [cornerDomain_def, rotRoot_isPos, hr, ↓reduceIte, Set.mem_ofPred_eq] at hlam
  have hstep_eq : cornerStep (rotRoot hn hm i j r) lam =
      lam.addCorner (rotRoot hn hm i j r).row (rotRoot hn hm i j r).col := by
    simp [cornerStep_def, hr]
  change quotDeg hn hm (mkPartIntClass hn hm (cornerStep (rotRoot hn hm i j r) lam)
      (i * (n : ℤ) + j * (m : ℤ))) = quotDeg hn hm q + 1
  rw [quotDeg_mk, hrhs, quotDeg_mk, hstep_eq, RectPartition.card_addCorner hlam]
  push_cast
  ring

/-- The quotient degree `quotDeg` is non-decreasing along `EquivClassLe`. -/
theorem equivClassLe_deg_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {p q : PartIntQuot n m hn hm}
    (hpq : EquivClassLe hn hm hcop p q) :
    quotDeg hn hm p ≤ quotDeg hn hm q := by
  induction hpq with
  | refl => exact le_refl _
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨r, hb_dom, hr, rfl⟩
    rw [equivClassAction_map_apply, rhoMor_val]
    simp only [↓reduceIte]
    have hdeg := equivClassStep_pos_quotDeg hn hm hr hb_dom
    omega

/-- Distinct elements ordered by `EquivClassLe` have strictly increasing quotient degree. -/
theorem quotDeg_lt_of_equivClassLe_ne {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {p q : PartIntQuot n m hn hm}
    (hpq : EquivClassLe hn hm hcop p q) (hne : p ≠ q) :
    quotDeg hn hm p < quotDeg hn hm q := by
  induction hpq using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab hbq _ =>
    rcases hab with ⟨r, ha_dom, hr, rfl⟩
    rw [equivClassAction_map_apply, rhoMor_val] at hbq
    simp only [↓reduceIte] at hbq
    have hstep := equivClassStep_pos_quotDeg hn hm hr ha_dom
    have hle := equivClassLe_deg_le hn hm hcop hbq
    omega

/-- Antisymmetry of the reachability order `EquivClassLe`. -/
theorem equivClassLe_antisymm {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {p q : PartIntQuot n m hn hm}
    (hpq : EquivClassLe hn hm hcop p q) (hqp : EquivClassLe hn hm hcop q p) :
    p = q := by
  by_contra hne
  have hlt := quotDeg_lt_of_equivClassLe_ne hn hm hcop hpq hne
  have hle := equivClassLe_deg_le hn hm hcop hqp
  omega

/-- The partial order structure on $[X \times \mathbb{Z}]$ induced by `EquivClassLe`. -/
@[instance_reducible]
def equivClassPartialOrder {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) : PartialOrder (PartIntQuot n m hn hm) where
  le := EquivClassLe hn hm hcop
  le_refl := equivClassLe_refl hn hm hcop
  le_trans _ _ _ := equivClassLe_trans hn hm hcop
  le_antisymm _ _ := equivClassLe_antisymm hn hm hcop

/-- Graded piece $[X \times \mathbb{Z}]_d = \{[\lambda, k] \mid \deg[\lambda, k] = d\}$. -/
def equivClassGrade {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℤ) :
    Set (PartIntQuot n m hn hm) :=
  { q | quotDeg hn hm q = d }

theorem bezout_decompose {n m : ℕ} (hcop : Nat.Coprime n m) (k : ℤ) :
    ∃ i j : ℤ, k = i * (n : ℤ) + j * (m : ℤ) := by
  have hgcd : (Nat.gcd n m : ℤ) = 1 := by
    rw [hcop.gcd_eq_one]
    rfl
  refine ⟨k * Nat.gcdA n m, k * Nat.gcdB n m, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab n m
  rw [hgcd] at hbez
  calc
    k = k * 1 := (mul_one k).symm
    _ = k * ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) := by rw [← hbez]
    _ = (k * Nat.gcdA n m) * (n : ℤ) + (k * Nat.gcdB n m) * (m : ℤ) := by ring

theorem equivClassLe_addCorner_step {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m}
    {r : Fin n} {s : Fin m} (houter : lam.IsOuterCorner r s) (k : ℤ) :
    EquivClassLe hn hm hcop
      (mkPartIntClass hn hm lam k) (mkPartIntClass hn hm (lam.addCorner r s) k) := by
  obtain ⟨i, j, rfl⟩ := bezout_decompose hcop k
  let root0 : IsoRoot n m := rotRoot hn hm (-i) (-j) (IsoRoot.pos r s)
  have hrot_inv : rotRoot hn hm i j root0 = IsoRoot.pos r s := by
    have heta_inv : (etaRootPerm (n := n) hm ^ i) ((etaRootPerm (n := n) hm ^ (-i))
        ((nuRootPerm (m := m) hn ^ j) ((nuRootPerm (m := m) hn ^ (-j)) (IsoRoot.pos r s)))) =
        IsoRoot.pos r s := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
        id_eq, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
        id_eq]
    have hcomm : (nuRootPerm (m := m) hn ^ j) ((etaRootPerm (n := n) hm ^ (-i))
        ((nuRootPerm (m := m) hn ^ (-j)) (IsoRoot.pos r s))) =
        (etaRootPerm (n := n) hm ^ (-i))
          ((nuRootPerm (m := m) hn ^ j) ((nuRootPerm (m := m) hn ^ (-j)) (IsoRoot.pos r s))) := by
      have hcomm1 : Commute (nuRootPerm (m := m) hn ^ j) (etaRootPerm (n := n) hm ^ (-i)) :=
        Commute.zpow_zpow (by ext x <;> rfl) j (-i)
      exact DFunLike.congr_fun hcomm1 _
    simp only [rotRoot_def, root0]
    rw [hcomm, heta_inv]
  have hdom : lam ∈ cornerDomain (rotRoot hn hm i j root0) := by
    rw [hrot_inv]
    simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
    exact houter
  have hstep := equivClassStep_mk hn hm hcop hdom
  rw [hrot_inv] at hstep
  simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte] at hstep
  refine Relation.ReflTransGen.single ⟨root0, ⟨lam, i, j, rfl, hdom⟩, ?_, ?_⟩
  · dsimp only [root0]
    rw [rotRoot_isPos]
    simp only [IsoRoot.pos_def]
  · rw [equivClassAction_map_apply, rhoMor_val]
    simp only [↓reduceIte]
    exact hstep.symm

theorem equivClassLe_of_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {mu lam : RectPartition n m}
    (hle : ∀ q : Fin n, mu.parts q ≤ lam.parts q) (k : ℤ) :
    EquivClassLe hn hm hcop (mkPartIntClass hn hm mu k) (mkPartIntClass hn hm lam k) := by
  suffices h : ∀ (d : ℕ) (nu : RectPartition n m),
      (∀ q : Fin n, nu.parts q ≤ lam.parts q) →
      lam.card - nu.card = d →
      EquivClassLe hn hm hcop (mkPartIntClass hn hm nu k) (mkPartIntClass hn hm lam k) from
    h (lam.card - mu.card) mu hle rfl
  intro d
  induction d with
  | zero =>
    intro nu hle hd
    have heq : nu = lam := by
      ext q
      have hsum_le : nu.card ≤ lam.card := Finset.sum_le_sum (fun r _ ↦ hle r)
      have hsum_eq : nu.card = lam.card := by omega
      by_contra hne
      have hlt : nu.parts q < lam.parts q := Nat.lt_of_le_of_ne (hle q) hne
      have hstrict : ∑ r ∈ Finset.univ, nu.parts r < ∑ r ∈ Finset.univ, lam.parts r :=
        Finset.sum_lt_sum (fun r _ ↦ hle r) ⟨q, Finset.mem_univ q, hlt⟩
      change nu.card < lam.card at hstrict
      omega
    subst heq
    exact equivClassLe_refl hn hm hcop _
  | succ d ih =>
    intro nu hle hd
    have hex : ∃ q : Fin n, nu.parts q < lam.parts q := by
      by_contra h0
      push Not at h0
      have heq : nu = lam := by
        ext q
        exact le_antisymm (hle q) (h0 q)
      subst heq
      omega
    let S := Finset.univ.filter (fun q : Fin n ↦ nu.parts q < lam.parts q)
    have hS : S.Nonempty := by
      rcases hex with ⟨q, hq⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    let q₀ := S.min' hS
    have hq₀_mem : q₀ ∈ S := Finset.min'_mem S hS
    have hq₀_lt : nu.parts q₀ < lam.parts q₀ := (Finset.mem_filter.mp hq₀_mem).2
    let r : Fin n := q₀.rev
    let s : Fin m := ⟨nu.parts q₀, lt_of_lt_of_le hq₀_lt (lam.le_cols q₀)⟩
    have houter : nu.IsOuterCorner r s := by
      refine ⟨?_, ?_⟩
      · dsimp only [r, s]
        rw [Fin.rev_rev]
      · simp only [RectPartition.conjPart_def, s]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ nu.parts q₀ < nu.parts q) =
            Finset.univ.filter (fun q : Fin n ↦ q.1 < q₀.1) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hgt
            by_contra hge
            have hanti := nu.antitone (by simp only [Fin.le_def]; omega : q₀ ≤ q)
            omega
          · intro hlt
            have hnot_mem : q ∉ S := by
              intro hmem
              have hle_min := Finset.min'_le S q hmem
              change q₀.1 ≤ q.1 at hle_min
              omega
            have heq_q : nu.parts q = lam.parts q := by
              have hnot_lt : ¬ nu.parts q < lam.parts q :=
                fun hlt' ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
              exact le_antisymm (hle q) (Nat.le_of_not_lt hnot_lt)
            have hanti := lam.antitone (by simp only [Fin.le_def]; omega : q ≤ q₀)
            omega
        rw [hfilt]
        calc
          (Finset.univ.filter (fun q : Fin n ↦ q.1 < q₀.1)).card
            = (Finset.range q₀.1).card := by
                refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact Finset.mem_range.mpr hq
                · intro _ _ _ _ h; exact Fin.ext h
                · intro a ha
                  rw [Finset.mem_range] at ha
                  exact ⟨⟨a, lt_trans ha q₀.2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
          _ = q₀.1 := Finset.card_range _
          _ = n - 1 - r.1 := by
                have hrev_r : r.1 = n - (q₀.1 + 1) := Fin.val_rev q₀
                have hq0 := q₀.2
                omega
    let nu' := nu.addCorner r s
    have hle' : ∀ q : Fin n, nu'.parts q ≤ lam.parts q := by
      intro q
      dsimp only [nu']
      rw [RectPartition.addCorner_parts_of_isOuterCorner houter]
      by_cases hq : q = r.rev
      · subst hq
        rw [Function.update_self]
        have hrev : r.rev = q₀ := Fin.rev_rev q₀
        have hlt_rev : nu.parts r.rev < lam.parts r.rev := by
          rw [hrev]; exact hq₀_lt
        omega
      · rw [Function.update_of_ne hq]
        exact hle q
    have hd' : lam.card - nu'.card = d := by
      have hc := RectPartition.card_addCorner houter
      change nu'.card = nu.card + 1 at hc
      have hcard_diff : lam.card - nu.card = d + 1 := hd
      have hsum_le : nu'.card ≤ lam.card := Finset.sum_le_sum (fun q _ ↦ hle' q)
      omega
    exact equivClassLe_trans hn hm hcop
      (equivClassLe_addCorner_step hn hm hcop houter k)
      (ih nu' hle' hd')

/-- Shifting the integer coordinate by $m$ increases the equivalence class in `EquivClassLe`:
$[\lambda, k] \le [\lambda, k + m]$ when $\gcd(n, m) = 1$. -/
theorem equivClassLe_add_m {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (k : ℤ) :
    EquivClassLe hn hm hcop
      (mkPartIntClass hn hm lam k) (mkPartIntClass hn hm lam (k + m)) := by
  let mu : RectPartition n m :=
    { parts := fun q ↦ if q.1 = 0 then m else lam.parts q
      antitone := fun q₁ q₂ hq ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact le_refl m
        · have hq' : q₁.1 ≤ q₂.1 := hq; omega
        · exact lam.le_cols q₂
        · exact lam.antitone hq
      le_cols := fun q ↦ by
        split_ifs
        · exact le_refl m
        · exact lam.le_cols q }
  have hle_mu : ∀ q : Fin n, lam.parts q ≤ mu.parts q := by
    intro q
    dsimp only [mu]
    split_ifs
    · exact lam.le_cols q
    · exact le_refl _
  have hfull_mu : mu.IsRowFull hn := by
    simp only [RectPartition.IsRowFull_def, mu]
    simp
  have hle_del : ∀ q : Fin n, mu.rowDel.parts q ≤ lam.parts q := by
    intro q
    rw [RectPartition.rowDel_parts]
    split_ifs with hq
    · dsimp only [mu]
      have hne : q.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact lam.antitone (Nat.le_succ q.1)
    · exact Nat.zero_le _
  have hstep1 := equivClassLe_of_le hn hm hcop hle_mu k
  have heq_class : mkPartIntClass hn hm mu k = mkPartIntClass hn hm mu.rowDel (k + m) :=
    Quot.sound (partIntRel_rowDel hn hm hfull_mu k)
  rw [heq_class] at hstep1
  exact equivClassLe_trans hn hm hcop hstep1 (equivClassLe_of_le hn hm hcop hle_del (k + m))

/-- Shifting the integer coordinate by $n$ increases the equivalence class in `EquivClassLe`:
$[\lambda, k] \le [\lambda, k + n]$ when $\gcd(n, m) = 1$. -/
theorem equivClassLe_add_n {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (k : ℤ) :
    EquivClassLe hn hm hcop
      (mkPartIntClass hn hm lam k) (mkPartIntClass hn hm lam (k + n)) := by
  let mu : RectPartition n m :=
    { parts := fun q ↦ max 1 (lam.parts q)
      antitone := fun _ _ hq ↦ max_le_max_left 1 (lam.antitone hq)
      le_cols := fun q ↦ max_le (by omega) (lam.le_cols q) }
  have hle_mu : ∀ q : Fin n, lam.parts q ≤ mu.parts q := fun q ↦ le_max_right 1 _
  have hfull_mu : mu.IsColFull hm := by
    rw [RectPartition.isColFull_iff_last_pos hn hm]
    exact le_max_left 1 _
  have hle_del : ∀ q : Fin n, mu.colDel.parts q ≤ lam.parts q := by
    intro q
    rw [RectPartition.colDel_parts]
    dsimp only [mu]
    omega
  have hstep1 := equivClassLe_of_le hn hm hcop hle_mu k
  have heq_class : mkPartIntClass hn hm mu k = mkPartIntClass hn hm mu.colDel (k + n) :=
    Quot.sound (partIntRel_colDel hn hm hfull_mu k)
  rw [heq_class] at hstep1
  exact equivClassLe_trans hn hm hcop hstep1 (equivClassLe_of_le hn hm hcop hle_del (k + n))

/-- Archimedean property of the graded poset $[X \times \mathbb{Z}]$ for $\gcd(n, m) = 1$:
for any $[\lambda, in + jm] \in [X \times \mathbb{Z}]$, there exists $K \in \mathbb{Z}$ such that
$[\lambda, in + jm] \le [\emptyset, Kmn]$. -/
theorem equivClassLe_archimedean {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i j : ℤ) :
    ∃ K : ℤ, EquivClassLe hn hm hcop
      (mkPartIntClass hn hm lam (i * n + j * m))
      (mkPartIntClass hn hm (RectPartition.empty n m) (K * ((m : ℤ) * (n : ℤ)))) := by
  have hshift : ∀ (u : ℕ) (hu : u ≤ n) (nu' : RectPartition n m),
      (∀ q : Fin n, nu'.parts q = if q.1 < u then m else 0) →
      ∀ (k₀ : ℤ),
      mkPartIntClass hn hm nu' k₀ =
        mkPartIntClass hn hm (RectPartition.empty n m) (k₀ + (u : ℤ) * (m : ℤ)) := by
    intro u
    induction u with
    | zero =>
      intro _ nu' hnu' k₀
      have hemp : nu' = RectPartition.empty n m := by
        ext q; rw [hnu' q]; rfl
      subst hemp; simp
    | succ u ihu =>
      intro hu nu' hnu' k₀
      have hfull' : nu'.IsRowFull hn := by
        simp only [RectPartition.IsRowFull_def]; rw [hnu' ⟨0, hn⟩]; simp
      have hrel' : mkPartIntClass hn hm nu' k₀ = mkPartIntClass hn hm nu'.rowDel (k₀ + m) :=
        Quot.sound (partIntRel_rowDel hn hm hfull' k₀)
      have hdel' : ∀ q : Fin n, nu'.rowDel.parts q = if q.1 < u then m else 0 := by
        intro q; rw [RectPartition.rowDel_parts]
        split_ifs with hq hqu hqu
        · rw [hnu' ⟨q.1 + 1, hq⟩]; simp [show q.1 + 1 < u + 1 by omega]
        · rw [hnu' ⟨q.1 + 1, hq⟩]; simp [show ¬ q.1 + 1 < u + 1 by omega]
        · have hq1 := q.2; omega
        · rfl
      rw [hrel', ihu (by omega) nu'.rowDel hdel' (k₀ + m)]
      congr 1
      push_cast
      ring
  have hle_full : ∀ q : Fin n, lam.parts q ≤ (RectPartition.full n m).parts q :=
    fun q ↦ lam.le_cols q
  have h1 := equivClassLe_of_le hn hm hcop hle_full (i * n + j * m)
  rw [hshift n (le_refl n) (RectPartition.full n m)
    (fun q ↦ by simp [RectPartition.full_def, q.2])] at h1
  let k₀ : ℕ := Int.toNat (|i| + 1)
  let k₁ : ℕ := Int.toNat (|j + n| + 1)
  have hi_le : i ≤ (k₀ : ℤ) * (m : ℤ) := by
    have hk0 : |i| + 1 ≤ (k₀ : ℤ) := Int.self_le_toNat _
    have hi_abs : i ≤ |i| := le_abs_self i
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    nlinarith
  have hj_le : j + (n : ℤ) ≤ (k₁ : ℤ) * (n : ℤ) := by
    have hk1 : |j + (n : ℤ)| + 1 ≤ (k₁ : ℤ) := Int.self_le_toNat _
    have hj_abs : j + (n : ℤ) ≤ |j + (n : ℤ)| := le_abs_self _
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
    nlinarith
  let d₁ : ℕ := Int.toNat ((k₀ : ℤ) * (m : ℤ) - i)
  let d₂ : ℕ := Int.toNat ((k₁ : ℤ) * (n : ℤ) - (j + (n : ℤ)))
  have hd₁ : (d₁ : ℤ) = (k₀ : ℤ) * (m : ℤ) - i := Int.toNat_of_nonneg (by linarith)
  have hd₂ : (d₂ : ℤ) = (k₁ : ℤ) * (n : ℤ) - (j + (n : ℤ)) := Int.toNat_of_nonneg (by linarith)
  have hadd_n : ∀ (u : ℕ) (k : ℤ),
      EquivClassLe hn hm hcop
        (mkPartIntClass hn hm (RectPartition.empty n m) k)
        (mkPartIntClass hn hm (RectPartition.empty n m) (k + (u : ℤ) * (n : ℤ))) := by
    intro u
    induction u with
    | zero => intro k; simp [equivClassLe_refl]
    | succ u ih =>
      intro k
      have heq : k + ((u + 1 : ℕ) : ℤ) * (n : ℤ) = (k + (u : ℤ) * (n : ℤ)) + (n : ℤ) := by
        push_cast; ring
      rw [heq]
      exact equivClassLe_trans hn hm hcop (ih k)
        (equivClassLe_add_n hn hm hcop (RectPartition.empty n m) _)
  have hadd_m : ∀ (u : ℕ) (k : ℤ),
      EquivClassLe hn hm hcop
        (mkPartIntClass hn hm (RectPartition.empty n m) k)
        (mkPartIntClass hn hm (RectPartition.empty n m) (k + (u : ℤ) * (m : ℤ))) := by
    intro u
    induction u with
    | zero => intro k; simp [equivClassLe_refl]
    | succ u ih =>
      intro k
      have heq : k + ((u + 1 : ℕ) : ℤ) * (m : ℤ) = (k + (u : ℤ) * (m : ℤ)) + (m : ℤ) := by
        push_cast; ring
      rw [heq]
      exact equivClassLe_trans hn hm hcop (ih k)
        (equivClassLe_add_m hn hm hcop (RectPartition.empty n m) _)
  refine ⟨(k₀ : ℤ) + (k₁ : ℤ), ?_⟩
  have hstep2 := equivClassLe_trans hn hm hcop h1
    (hadd_n d₁ ((i * (n : ℤ) + j * (m : ℤ)) + (n : ℤ) * (m : ℤ)))
  have hstep3 := equivClassLe_trans hn hm hcop hstep2
    (hadd_m d₂ (((i * (n : ℤ) + j * (m : ℤ)) + (n : ℤ) * (m : ℤ)) + (d₁ : ℤ) * (n : ℤ)))
  have hfinal_k : ((i * (n : ℤ) + j * (m : ℤ)) + (n : ℤ) * (m : ℤ)) + (d₁ : ℤ) * (n : ℤ) +
      (d₂ : ℤ) * (m : ℤ) = ((k₀ : ℤ) + (k₁ : ℤ)) * ((m : ℤ) * (n : ℤ)) := by
    rw [hd₁, hd₂]
    ring
  rw [hfinal_k] at hstep3
  exact hstep3

end GradedPoset

section DefinitionalApi

theorem equivClassAction_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    equivClassAction hn hm hcop =
      { obj := fun r ↦ ⟨equivClassDomain hn hm r⟩
        map := (equivClassAction hn hm hcop).map
        map_id := (equivClassAction hn hm hcop).map_id
        map_comp := (equivClassAction hn hm hcop).map_comp } := rfl

end DefinitionalApi

end Papers.arxiv_2412_16259
