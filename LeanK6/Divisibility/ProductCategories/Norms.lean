/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module
public import LeanK6.Divisibility.TraceEstimates.Marks

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductComparison
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center LeanK6.TraceBounds.Plank
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}
  {be : Basis (ι × ι) (Local p) E} {hbe : Fits be (times t t)}
  {he : read be = grid (read b) (cop (read b))}
  {M : Forgotten be hbe}
  {A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U}

def Formula (Q : Central b hb N)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : read be = grid (read b) (cop (read b))) (M : Forgotten be hbe) : Prop :=
  (∀ (X Y : Tile b hb) (a : Maps X.L Y.L) (c : Maps X.R Y.R),
    ∃ h : a.val ⊗ₖ c.val ∈ arrows (X.out hs he).R (Y.out hs he).R,
      Q.r X.l Y.l a + Q.r X.r Y.r c ≤
        M.gauge (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y)
          ⟨a.val ⊗ₖ c.val,h⟩) ∧
  (∀ {U V W Z : Letter.{0} (times t t) (read be)}
    (u : Form be hbe U) (v : Form be hbe V) (w : Form be hbe W) (z : Form be hbe Z)
    (f : arrows U.R V.R) (g : arrows W.R Z.R),
    M.gauge (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,arrows.tensor (read_valid be hbe) f.property g.property⟩ =
      M.gauge u v f + M.gauge w z g)

theorem equation_7_1 (carry : Cover.Carries be hbe Q A M) : Formula Q hs he M := by
  refine ⟨?_, fun u v w z f g => M.tensor u v w z f g⟩
  intro X Y a c
  apply carry (Tile.display be hbe hs he X) (Tile.display be hbe hs he Y)
    (Q.r X.l Y.l a + Q.r X.r Y.r c) (a.val ⊗ₖ c.val)
  rw [Cover.assign_display, Cover.assign_display]
  intro i j
  change Admits Q X Y (Q.r X.l Y.l a + Q.r X.r Y.r c)
    ((1 : Matrix Y.V Y.V K) * (a.val ⊗ₖ c.val) * (1 : Matrix X.V X.V K))
  rw [Matrix.one_mul, Matrix.mul_one]
  exact Admits.basis a c le_rfl

theorem Formula.right {Q : Central b hb N} (price : Formula Q hs he M)
    {U V : Tag be hbe} (W : Tag be hbe) {F : Matrix V.V U.V (Local p)}
    {r : WithTop ℝ} (h : Bound M U V F r) (hw : Bound M W W 1 0) :
    Bound M (U.prod W) (V.prod W) (F ⊗ₖ (1 : Matrix W.V W.V K)) r := by
  have eq := price.2 U.form V.form W.form W.form ⟨F,h.choose⟩ ⟨1,hw.choose⟩
  refine ⟨arrows.tensor (read_valid be hbe) h.choose hw.choose,?_⟩
  exact (le_add_of_le_of_nonneg h.choose_spec hw.choose_spec).trans_eq eq.symm

end Product
end LeanK6.Divisibility.ProductComparison
end
