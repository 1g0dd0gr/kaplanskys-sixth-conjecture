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

public import LeanK6.Moduli.Stacks.ChartMaps.LocalMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}


namespace LocalMap
variable (F : LocalMap A B) {i j l x y z : A.Obj}

abbrev domain (i j : A.Obj) := {p : Orbifold.Arrow A.Obj | p.src ∈ F.U i ∧ p.tgt ∈ F.U j}

variable {u v : Orbifold.Arrow A.Obj}

theorem op_domain (i j : A.Obj) : IsOpen (F.domain i j) :=
  ((F.op i).preimage A.source).inter ((F.op j).preimage A.target)

def inside (p : Path u v) (h : u ∈ F.domain i j) (k : v ∈ F.domain i j)
    (m : range p ⊆ F.domain i j) : Path (⟨u,h⟩ : F.domain i j) ⟨v,k⟩ where
  toFun t := ⟨p t,m (mem_range_self t)⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem square (p : Path u v) (h : u ∈ F.domain i j) (k : v ∈ F.domain i j)
    (m : range p ⊆ F.domain i j) :
    F.piece h.1 k.1 ≫ F.change k.1 k.2 v.hom =
      F.change h.1 h.2 u.hom ≫ F.piece h.2 k.2 := by
  let q := F.inside p h k m
  have s : Continuous (fun a : F.domain i j => (⟨a.val.src,a.property.1⟩ : F.U i)) :=
    (A.source.comp continuous_subtypeVal).subtype_mk _
  have t : Continuous (fun a : F.domain i j => (⟨a.val.tgt,a.property.2⟩ : F.U j)) :=
    (A.target.comp continuous_subtypeVal).subtype_mk _
  rw [F.piece_path _ _ (q.map s),F.piece_path _ _ (q.map t)]
  exact B.square (q.map (F.continuous i j))

def jump (f : x ⟶ y) := F.change (F.mem x) (F.mem y) f

theorem step_square (p : Path u v) (h : u ∈ F.domain i j) (k : v ∈ F.domain i j)
    (m : range p ⊆ F.domain i j) :
    F.step h.1 k.1 ≫ F.jump v.hom = F.jump u.hom ≫ F.step h.2 k.2 := by
  unfold step jump
  rw [Category.assoc,Category.assoc,F.change_comp,Category.id_comp,
    ← Category.assoc (F.change _ _ u.hom),F.change_comp,Category.comp_id]
  calc
    _ = F.change (F.mem u.src) h.1 (𝟙 _) ≫
        (F.piece h.1 k.1 ≫ F.change k.1 k.2 v.hom) ≫ F.change k.2 (F.mem v.tgt) (𝟙 _) := by
          rw [Category.assoc (F.piece _ _),F.change_comp,Category.comp_id]
    _ = _ := by
          rw [F.square p h k m,Category.assoc (F.change h.1 h.2 _),← Category.assoc,
            F.change_comp,Category.id_comp]

theorem overlap (h : x ∈ F.U i) (k : y ∈ F.U i) (r : x ∈ F.U j)
    (s : y ∈ F.U j) (u : JoinedIn (F.U i ∩ F.U j) x y) :
    F.step h k = F.step r s := by
  obtain ⟨p,hp⟩ := u
  have a := F.step_square (p.map A.unit) (i:=i) (j:=j) ⟨h,r⟩ ⟨k,s⟩ (by
    rintro _ ⟨t,rfl⟩
    exact hp t)
  change F.step h k ≫ F.jump (𝟙 y) = F.jump (𝟙 x) ≫ F.step r s at a
  erw [jump,jump,F.change_id,F.change_id,Category.id_comp,Category.comp_id] at a
  exact a

def steps : Steps F.atPoint :=
  ⟨F.U,F.op,F.mem,F.step,F.step_comp,F.overlap⟩

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

