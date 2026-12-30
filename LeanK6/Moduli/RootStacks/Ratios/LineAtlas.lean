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

public import LeanK6.Moduli.RootStacks.Ratios.LinePoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line

variable {x y z : Point m S}

def scale (p : x ⟶ y) (k : Index m) : S.unopˣ := p.scale k

@[ext] theorem hom_ext {p q : x ⟶ y} (e : ∀ k, scale p k = scale q k) : p = q :=
  Arrow.ext e

theorem sections (p : x ⟶ y) (k : Index m) :
    (scale p k : S.unop) * coord y k = coord x k := p.sections k

@[simp] theorem scale_id (x : Point m S) (k : Index m) : scale (𝟙 x) k = 1 := rfl

@[simp] theorem scale_comp (p : x ⟶ y) (q : y ⟶ z) (k : Index m) :
    scale (p ≫ q) k = scale p k * scale q k := rfl

@[simp] theorem scale_push (f : T ⟶ S) (p : x ⟶ y) (k : Index m) :
    scale ((atlas m).map f p) k = Units.map f.unop.hom.toMonoidHom (scale p k) := rfl

variable {P : Sieve S} (h : P ∈ etaleTopology S)
include h

theorem unique (p q : x ⟶ y)
    (e : ∀ {T : Site} (f : T ⟶ S), P f → (atlas m).map f p = (atlas m).map f q) :
    p = q := by
  refine hom_ext fun k => Units.ext (Frame.Transport.unique_scalar h _ _ ?_)
  intro T f hf
  exact congrArg (fun a => (scale a k : T.unop)) (e f hf)

theorem glue (p : (atlas m).Compatible P x y) :
    ∃ a : x ⟶ y, ∀ {T : Site} (f : T ⟶ S) (hf : P f), (atlas m).map f a = p.app f hf := by
  choose a ha using fun k : Index m => Frame.Transport.glue_unit h
    (fun f hf => scale (p.app f hf) k)
    (fun f hf g => congrArg (fun u => scale u k) (p.res f hf g))
  have e (k : Index m) : (a k : S.unop) * coord y k = coord x k := by
    apply Frame.Transport.unique_scalar h
    intro T f hf
    rw [map_mul,← coord_pull,← coord_pull]
    have u : f.unop.hom (a k : S.unop) = (scale (p.app f hf) k : T.unop) :=
      congrArg Units.val (ha k f hf)
    rw [u,sections]
  exact ⟨Arrow.mk a e,fun f hf => hom_ext fun k => ha k f hf⟩

instance prestack : (atlas m).Prestack where
  unique {_ _} h {_ _} p q e := unique h p q e
  glue {_ _} h {_ _} p := glue h p

abbrev Bundle (m : ℕ) (S : Site) := Section (atlas m) S

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
