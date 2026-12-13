package org.example;

import java.util.Arrays;

public final class ImmutableIntArray {
    public static final ImmutableIntArray EMPTY = new ImmutableIntArray(new int[0]);

    private final int[] data;

    private ImmutableIntArray(int[] data) {
        this.data = data;
    }

    public static ImmutableIntArray of(int... values) {
        return values.length == 0 ? EMPTY : new ImmutableIntArray(values.clone());
    }

    public int get(int i) {
        if (i < 0 || i >= data.length)
            throw new ArrayIndexOutOfBoundsException("index " + i + " out of bounds for length " + data.length);
        return data[i];
    }

    public ImmutableIntArray set(int i, int v) {
        if (i < 0) throw new ArrayIndexOutOfBoundsException("negative index " + i);
        int[] r = Arrays.copyOf(data, Math.max(data.length, i + 1));
        r[i] = v;
        return new ImmutableIntArray(r);
    }

    public int length() {
        return data.length;
    }

    public int[] toArray() {
        return data.clone();
    }

    @Override public boolean equals(Object o) {
        return o instanceof ImmutableIntArray && Arrays.equals(data, ((ImmutableIntArray) o).data);
    }
    @Override public int hashCode() {
        return Arrays.hashCode(data);
    }
    @Override public String toString() {
        return Arrays.toString(data);
    }
}
