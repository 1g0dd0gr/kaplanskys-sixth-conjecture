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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchInclusion
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed

structure Normal (p : Framed m r S) where
  obj : Local m r S
  iso : frame obj ⟶ p

namespace Normal

variable {p : Framed m r S} {q : Framed m r T} {w : Framed m r U}
    (x : Normal p) (y : Normal q) (z : Normal w)

def adjust {p' : Framed m r S} (a : p ⟶ p') : Normal p' :=
  ⟨x.obj,x.iso ≫ a⟩

def pull (f : T ⟶ S) : Normal (p.pull f) :=
  ⟨x.obj.pull f,inv (reset x.obj f) ≫ res f x.iso⟩

def transition (f : T ⟶ S) (a : p.pull f ⟶ q) : x.obj.pull f ⟶ y.obj :=
  (frameHom _ _).symm ((x.pull f).iso ≫ a ≫ inv y.iso)

theorem transition_frame (f : T ⟶ S) (a : p.pull f ⟶ q) :
    frameHom _ _ (x.transition y f a) =
      inv (reset x.obj f) ≫ res f x.iso ≫ a ≫ inv y.iso := by
  rw [transition,Equiv.apply_symm_apply]
  exact Category.assoc _ _ _

theorem frame_res {a b : Local m r S} (f : T ⟶ S) (p : a ⟶ b) :
    frameHom (a.pull f) (b.pull f) ((roots m r).map f p) =
      inv (reset a f) ≫ res f (frameHom a b p) ≫ reset b f := by
  rw [reset_natural,IsIso.inv_hom_id_assoc]

theorem transition_id : x.transition x (𝟙 S) (𝟙 _) = 𝟙 x.obj := by
  apply (frameHom _ _).injective
  refine Eq.trans ?_ (frameHom_id x.obj).symm
  rw [transition_frame]
  change inv (𝟙 (frame x.obj)) ≫ res (𝟙 S) x.iso ≫ 𝟙 p ≫ inv x.iso = 𝟙 _
  rw [IsIso.inv_id,Category.id_comp,res_refl]
  exact (congrArg (x.iso ≫ ·) (Category.id_comp (inv x.iso))).trans (IsIso.hom_inv_id _)

theorem transition_comp (f : T ⟶ S) (g : U ⟶ T) (a : p.pull f ⟶ q) (b : q.pull g ⟶ w) :
    (roots m r).map g (x.transition y f a) ≫ y.transition z g b =
      x.transition z (g ≫ f) (res g a ≫ b) := by
  apply (frameHom _ _).injective
  refine Eq.trans ?_ (x.transition_frame z (g ≫ f) (res g a ≫ b)).symm
  rw [frameHom_comp,frame_res,transition_frame,transition_frame,
    ← reset_chain,IsIso.inv_comp]
  simp only [res_comp,res_inv,res_chain,Category.assoc,
    IsIso.hom_inv_id_assoc,IsIso.inv_hom_id_assoc]

end Normal

theorem normalizes (p : Framed m r S) (f : T ⟶ S) (h : Frame.sieve (Z:=S) p.value f) :
    Nonempty (Normal (p.pull f)) := by
  obtain ⟨i,x,⟨a⟩⟩ := h
  let y := Bundled.chartObj (S:=T) i x
  have e : frame y = Framed.mk (S:=T) (tree i) x.frame :=
    congrArg (fun z : Slice (tree i) r T.unop => Framed.mk (S:=T) (tree i) z.frame)
      (Bundled.chartObj_read (S:=T) i x)
  exact ⟨⟨y,eqToHom e ≫ a⟩⟩

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
