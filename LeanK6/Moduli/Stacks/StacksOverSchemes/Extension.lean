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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Separated
public import LeanK6.Moduli.Stacks.Properness.ValuedMaps
public import LeanK6.Moduli.Stacks.Properness.EtaleSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {ι : Type} {c : ι → Diagonal X}
    {K : Type} [Field K] [Algebra ℂ K]

theorem IsAtlas.integral (h : IsAtlas c) : IntegralLifts c := by
  intro L _ _ _ O _ _ x
  obtain ⟨W,s⟩ := h O x
  obtain ⟨i,q,hq,e⟩ := s (IsLocalRing.maximalIdeal O) inferInstance
  obtain ⟨g,hg⟩ := etale_section O (W i).p (W i).etale q hq e
  have f := (W i).liftAlong g
  rw [hg] at f
  exact ⟨i,Affine.push g (W i).z,⟨f ≫ (X.unit O).app x⟩⟩

theorem IsAtlas.field (h : IsAtlas c) : FieldLifts c := by
  intro L _ _ O _ _ x
  obtain ⟨W,s⟩ := h L x
  obtain ⟨i,q,hq,_⟩ := s ⊥ inferInstance
  have : Nontrivial (W i).T := ⟨⟨0,1,fun e =>
    hq.ne_top ((Ideal.eq_top_iff_one q).mpr (e ▸ q.zero_mem))⟩⟩
  have ft := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp (W i).etale).2.2
  obtain ⟨e,g,hg⟩ := ValuedExtension.point O _ ft
  have f := (W i).liftAlong g
  rw [hg] at f
  exact ⟨e,i,Affine.push g (W i).z,⟨f⟩⟩

theorem Space.Extends.closed (h : X.Extends) : X.ExtendsClosed := by
  intro L _ _ _ O _ _ x
  obtain ⟨e,y,⟨u⟩⟩ := h L O x
  refine ⟨(X.pull e.backRing).obj y,⟨?_⟩⟩
  exact inv ((X.unit L).app x) ≫ inv (RepresentableFamilies.transition x e.inclusion e.back _ e.back_inclusion) ≫
    (X.pull e.back).map u ≫
    RepresentableFamilies.transition y (fieldMap e.ring) e.back _ e.backRing_comm.symm ≫
    (X.chain e.backRing (fieldMap O)).app y

theorem IntegralLifts.proper (h : IntegralLifts c) (δ : Distinct c) (v : X.ExtendsClosed) (i : ι) :
    ProperByValuations (c i).s (c i).t := by
  apply Valuative.extension
  apply (valuative_iff_extension _ _).mpr
  intro L _ _ _ O _ _ a
  obtain ⟨y,⟨b⟩⟩ := v L O ((c i).a.obj a)
  obtain ⟨j,z,⟨u⟩⟩ := h L O y
  let f := b ≫ inv ((X.pull (fieldMap O)).map u) ≫ (c j).a.base (fieldMap O) z
  have e := δ L i j a (Affine.generic O z) f
  subst j
  exact ⟨z,_,(c i).start f,(c i).stop f⟩


theorem FieldLifts.extends (h : FieldLifts c)
    (v : ∀ i, ProperByValuations (c i).s (c i).t) : X.Extends := by
  intro L _ _ O _ _ x
  obtain ⟨e,i,z,⟨a⟩⟩ := h L O x
  obtain ⟨d,w,r,hs,ht⟩ := v i e.field e.ring z
  refine ⟨e.trans d,(c i).a.obj w,⟨?_⟩⟩
  exact (X.chain e.inclusion d.inclusion).app x ≫ inv ((X.pull d.inclusion).map a) ≫
    (c i).a.base d.inclusion z ≫ (c i).decode r hs ht ≫ inv ((c i).a.base (fieldMap d.ring) w)

theorem IsAtlas.proper_iff (h : IsAtlas c) (δ : Distinct c) :
    X.Proper ↔ (∀ i, FiniteDiagonal (c i).s (c i).t) ∧
      (∀ i, ProperByValuations (c i).s (c i).t) :=
  ⟨fun a => ⟨fun i => a.1.finite (c i),h.integral.proper δ a.2.closed⟩,
    fun a => ⟨h.integral.separated δ a.1,h.field.extends a.2⟩⟩


end LeanK6.Divisibility.Algebraic.Fibered
end
