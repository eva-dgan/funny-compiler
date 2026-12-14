import java.util.Arrays;

/**
 * Рантайм-представление типа int[] языка Funny на JVM: неизменяемое значение-массив.
 * Запись a[i] = v компилируется в a = a.set(i, v) (новый массив, исходный не меняется), поэтому
 * присваивание и передача в функцию безопасно разделяют ссылку (семантика копирования сохраняется).
 */
public final class ImmutableIntArray {
    public static final ImmutableIntArray EMPTY = new ImmutableIntArray(new int[0]);

    private final int[] data;

    private ImmutableIntArray(int[] data) { this.data = data; }

    public static ImmutableIntArray of(int... values) {
        return values.length == 0 ? EMPTY : new ImmutableIntArray(values.clone());
    }

    /** Чтение a[i]: выход за границы — ArrayIndexOutOfBoundsException. */
    public int get(int i) {
        if (i < 0 || i >= data.length)
            throw new ArrayIndexOutOfBoundsException("index " + i + " out of bounds for length " + data.length);
        return data[i];
    }

    /** set(a, i, v): длина max(length(a), i+1), промежуток заполнен нулями; i &lt; 0 — исключение. */
    public ImmutableIntArray set(int i, int v) {
        if (i < 0) throw new ArrayIndexOutOfBoundsException("negative index " + i);
        int[] r = Arrays.copyOf(data, Math.max(data.length, i + 1));
        r[i] = v;
        return new ImmutableIntArray(r);
    }

    public int length() { return data.length; }

    public int[] toArray() { return data.clone(); }

    @Override public boolean equals(Object o) { return o instanceof ImmutableIntArray && Arrays.equals(data, ((ImmutableIntArray) o).data); }
    @Override public int hashCode() { return Arrays.hashCode(data); }
    @Override public String toString() { return Arrays.toString(data); }
}
