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

public import LeanK6.TensorNorms.TensorTrees.Cross
public import LeanK6.TensorNorms.TensorTrees.Tests

/-! # Both signs of the braiding pass to the limit in tree coordinates -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc



theorem braid (u v : W S) : R.Rel (u.tensor v) (v.tensor u)
    (fun _ => cross (X u).A (X v).R)
    (cross (Y u).A (Y v).R) := by
  refine ⟨fun n => (R.stage n).legal (.braid (.atom (X u)) (.atom (X v))),
    R.limit.legal (.braid (.atom (Y u)) (.atom (Y v))),?_⟩
  rintro d h ⟨a,c₀,i,j,l⟩
  exact R.column (u := u.tensor v) (v := v.tensor u) (i := h) (j := ⟨a,c₀,i,j,l⟩)
    (f := fun _ => cross (X u).A (X v).R) (g := cross (Y u).A (Y v).R)
    (s := fun n m => D.crossing F (R.x n) a c₀ d m l)
    (t' := fun m => D.crossing F R.y a c₀ d m l)
    (fun m => ⟨c₀,a,j,i,m⟩)
    (fun m => R.converges ⟨.braid a c₀ d false, LeanK6.Structure.single F.n (c₀,a,d) m,
      LeanK6.Structure.single F.n (a,c₀,d) l⟩)
    (fun n => (R.finite n).braid_all u v a c₀ d i j l)
    (R.infinite.braid_all u v a c₀ d i j l)

theorem unbraid (u v : W S) : R.Rel (v.tensor u) (u.tensor v)
    (fun _ => inverseCross (X u).A (X v).R (antipode (read b)))
    (inverseCross (Y u).A (Y v).R (antipode (read c))) := by
  refine ⟨fun n => (R.stage n).legal (.unbraid (.atom (X u)) (.atom (X v))),
    R.limit.legal (.unbraid (.atom (Y u)) (.atom (Y v))),?_⟩
  rintro d h ⟨c₀,a,j,i,l⟩
  exact R.column (u := v.tensor u) (v := u.tensor v) (i := h) (j := ⟨c₀,a,j,i,l⟩)
    (f := fun _ => inverseCross (X u).A (X v).R (antipode (read b)))
    (g := inverseCross (Y u).A (Y v).R (antipode (read c)))
    (s := fun n m => D.uncrossing F (R.x n) a c₀ d m l)
    (t' := fun m => D.uncrossing F R.y a c₀ d m l)
    (fun m => ⟨a,c₀,i,j,m⟩)
    (fun m => R.converges ⟨.braid a c₀ d true, LeanK6.Structure.single F.n (a,c₀,d) m,
      LeanK6.Structure.single F.n (c₀,a,d) l⟩)
    (fun n => (R.finite n).unbraid_all u v a c₀ d i j l)
    (R.infinite.unbraid_all u v a c₀ d i j l)


end Bridge
end LeanK6.Tree
