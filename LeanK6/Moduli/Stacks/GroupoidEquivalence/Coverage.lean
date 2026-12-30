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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Routes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

namespace Windows
variable {P} (W : P.Windows) {i j : M.space}

variable [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space] (o : M.space)

def Covered {s t : A.Orb} (p : s ⟶ t) : Prop :=
  ∀ (x y : P.X) (h : P.base x = A.point s) (k : P.base y = A.point t),
    ∃ g, A.jump (eqToHom h) ≫ p ≫ A.jump (eqToHom k.symm) = W.route o x y g

theorem jump_covered (g : a ⟶ b) : W.Covered o (A.jump g) := by
  intro x y h k
  rw [← A.jump_comp,← A.jump_comp]
  exact ⟨_,(W.route_jump o _).symm⟩

variable [ContinuousConstSMul M.group M.space]

theorem comp_covered {s t u : A.Orb} {p : s ⟶ t} {q : t ⟶ u}
    (hp : W.Covered o p) (hq : W.Covered o q) : W.Covered o (p ≫ q) := by
  intro x z h k
  obtain ⟨y,j⟩ := P.fixed (A.point t)
  obtain ⟨g,r⟩ := hp x y h j
  obtain ⟨m,l⟩ := hq y z j k
  refine ⟨g*m,?_⟩
  rw [← W.route_comp o x y z,← r,← l]
  simp only [Category.assoc]
  rw [← Category.assoc (A.jump (eqToHom j.symm)),← A.jump_comp,eqToHom_trans,eqToHom_refl,
    A.jump_id,Category.id_comp]

theorem arc_covered (p : Path x y) : W.Covered o (P.arc p) := by
  intro u v h k
  change P.base u = P.base x at h
  change P.base v = P.base y at k
  rw [← W.route_arc o p,← W.route_jump o (eqToHom h),← W.route_jump o (eqToHom k.symm),
    W.route_comp,W.route_comp]
  exact ⟨_,rfl⟩

omit [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space]
  [ContinuousConstSMul M.group M.space] in
theorem arc_cast (p : Path a b) (q : Path x y) (r : ∀ t, P.base (q t) = p t)
    (h : P.base x = a) (k : P.base y = b) :
    A.segment ⟦p⟧ = A.jump (eqToHom h.symm) ≫ P.arc q ≫ A.jump (eqToHom k) := by
  subst a b
  have d : p = q.map P.base.continuous := Path.ext (funext fun t => (r t).symm)
  rw [d,eqToHom_refl,eqToHom_refl,A.jump_id,A.jump_id,Category.id_comp,Category.comp_id]
  rfl

theorem local_covered (p : Path a b) {i : A.Obj} (h : Set.range p ⊆ P.left.U i) :
    W.Covered o (A.segment ⟦p⟧) := by
  let r := P.left.s i
  let f := (P.left.U i).domRestrict r
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (P.left.cont i)
  obtain ⟨ha,hb⟩ := path_endpoints p h
  let q : Path (⟨a,ha⟩ : P.left.U i) ⟨b,hb⟩ :=
    ⟨⟨fun t => ⟨p t,h (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  rw [arc_cast p (q.map hf) (fun t => P.left.proj i _ (q t).property)
    (P.left.proj i a ha) (P.left.proj i b hb)]
  exact W.comp_covered o (W.jump_covered _ _) (W.comp_covered o (W.arc_covered _ _) (W.jump_covered _ _))

theorem segment_covered (p : Path.Homotopic.Quotient a b) : W.Covered o (A.segment p) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine PathClasses.path_induction P.left.U P.left.op (fun x => ⟨_,P.left.mem x⟩)
    (fun q => W.Covered o (A.segment ⟦q⟧)) (fun q _ => W.local_covered o q) ?_ ?_ p
  · intro x y z q r h k
    exact (A.segment_trans ⟦q⟧ ⟦r⟧).symm ▸ W.comp_covered o h k
  · intro x y p q h k
    exact (congrArg A.segment (_root_.Quotient.sound h)) ▸ k

theorem covered {s t : A.Orb} (p : s ⟶ t) : W.Covered o p :=
  A.induction (W.Covered o) (W.segment_covered o) (W.jump_covered o)
    (fun _ _ => W.comp_covered o) p

theorem reconstruct (p : P.pt x ⟶ P.pt y) : W.route o x y (P.relative x y p) = p := by
  obtain ⟨g,h⟩ := W.covered o p x y rfl rfl
  simp only [eqToHom_refl,A.jump_id,Category.id_comp] at h
  change p ≫ 𝟙 (P.pt y) = _ at h
  rw [Category.comp_id] at h
  rw [h,W.route_relative]

def equivalence (x y : P.X) : (P.pt x ⟶ P.pt y) ≃ M.group where
  toFun := P.relative x y
  invFun := W.route o x y
  left_inv := W.reconstruct o
  right_inv := W.route_relative o x y

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

