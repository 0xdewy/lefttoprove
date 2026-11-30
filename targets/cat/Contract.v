From Stdlib Require Import List Strings.Byte.

(* Success for finite input with conforming, progressing streams. *)
Definition implements_identity (run : list byte -> list byte -> Prop) : Prop :=
  forall input output, run input output <-> output = input.
