From Stdlib Require Import List Strings.Byte.
Import ListNotations.

Fixpoint line_prefix (limit : nat) (input : list byte) {struct input} : list byte :=
  match limit, input with
  | S remaining, value :: rest =>
      value :: line_prefix (if Byte.eqb value Byte.x0a then remaining else limit) rest
  | _, _ => []
  end.

Definition implements_line_prefix (run : nat -> list byte -> list byte -> Prop) : Prop :=
  forall limit input output, run limit input output <-> output = line_prefix limit input.
