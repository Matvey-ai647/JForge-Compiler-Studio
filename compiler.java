import java.io.BufferedReader;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.io.Reader;
import java.io.PrintStream;
import java.io.StringReader;
import java.lang.reflect.InvocationTargetException;
import java.net.URI;
import java.net.URL;
import java.net.URLClassLoader;
import java.net.http.HttpClient;
import java.net.http.HttpRequest;
import java.net.http.HttpResponse;
import java.nio.charset.StandardCharsets;
import java.nio.file.AtomicMoveNotSupportedException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.nio.file.StandardCopyOption;
import java.sql.Connection;
import java.sql.Driver;
import java.sql.DriverManager;
import java.sql.PreparedStatement;
import java.sql.SQLException;
import java.sql.ResultSet;
import java.sql.ResultSetMetaData;
import java.sql.Statement;
import java.sql.Timestamp;
import java.time.Duration;
import java.time.Instant;
import java.time.ZoneId;
import java.time.format.DateTimeFormatter;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Base64;
import java.util.List;
import java.util.Locale;
import java.util.Properties;
import java.util.Scanner;
import java.util.ServiceLoader;
import java.util.function.Consumer;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.TimeUnit;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.net.URLEncoder;

import javax.swing.AbstractAction;
import javax.swing.BorderFactory;
import javax.swing.Box;
import javax.swing.BoxLayout;
import javax.swing.JButton;
import javax.swing.JCheckBox;
import javax.swing.JComboBox;
import javax.swing.JComponent;
import javax.swing.JDialog;
import javax.swing.JFileChooser;
import javax.swing.JFrame;
import javax.swing.JLabel;
import javax.swing.JList;
import javax.swing.KeyStroke;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JPasswordField;
import javax.swing.JProgressBar;
import javax.swing.JScrollPane;
import javax.swing.JSplitPane;
import javax.swing.JTable;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.SwingUtilities;
import javax.swing.SwingWorker;
import javax.swing.Timer;
import javax.swing.table.DefaultTableModel;
import javax.swing.filechooser.FileNameExtensionFilter;
import java.awt.BorderLayout;
import java.awt.CardLayout;
import java.awt.Color;
import java.awt.Component;
import java.awt.Desktop;
import java.awt.Font;
import java.awt.FlowLayout;
import java.awt.Frame;
import java.awt.Graphics;
import java.awt.GridLayout;
import java.awt.GraphicsEnvironment;
import java.awt.Image;
import java.awt.event.FocusAdapter;
import java.awt.event.FocusEvent;
import java.awt.event.InputEvent;
import java.awt.event.KeyEvent;
import java.awt.event.WindowAdapter;
import java.awt.event.WindowEvent;

import java.awt.image.BufferedImage;
import javax.imageio.ImageIO;
import javax.lang.model.element.Element;
import javax.lang.model.element.ElementKind;
import javax.lang.model.element.ExecutableElement;
import javax.lang.model.element.TypeElement;
import javax.lang.model.element.VariableElement;
import javax.tools.Diagnostic;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaCompiler;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.StandardJavaFileManager;
import javax.tools.ToolProvider;

import com.sun.source.tree.CompilationUnitTree;
import com.sun.source.tree.Tree;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreePathScanner;
import com.sun.source.util.TreeScanner;
import com.sun.source.util.Trees;

/**
 * Как активировать компилятор JForge Compiler Studio:
 * Чтобы активировать компилятор, ниже смотрите команду активации компилятора
 * Активировать последнюю версию: java compiler.java
 * 
 * Написано в среде разработки VS Code, протестировано на Intellij IDEA
 */
public class compiler {
    private static final String VERSION = "5.22.6";
    private static final Path ANALYZER_RESULTS = Paths.get("compiler-analyzer-results.txt");
    private static final Path DEBUG_RESULTS = Paths.get("compiler-debug-results.txt");
    private static final Path COMPILER_SETTINGS = Paths.get(System.getProperty("user.home"),
            ".java-compiler-scripts-manager", "compiler.properties");
    private static final Path DATABASE_SETTINGS = Paths.get(System.getProperty("user.home"),
            ".java-compiler-scripts-manager", "database.properties");
    private static final Path SUPPORT_SETTINGS = Paths.get(System.getProperty("user.home"),
            ".java-compiler-scripts-manager", "support.properties");
    private static final Path SESSION_HISTORY = Paths.get(System.getProperty("user.home"),
            ".java-compiler-scripts-manager", "sessions.tsv");
    private static final Path SESSION_DELETIONS = Paths.get(System.getProperty("user.home"),
            ".java-compiler-scripts-manager", "sessions.deleted");
    private static final DateTimeFormatter SESSION_DATE_FORMAT =
            DateTimeFormatter.ofPattern("yyyy-MM-dd HH:mm:ss").withZone(ZoneId.systemDefault());
    private static boolean connected = true;
    private static volatile Connection databaseConnection;
    private static URLClassLoader databaseDriverLoader;
    private static final Object COMMAND_OUTPUT_LOCK = new Object();
    private static BufferedImage guiAppIcon;

    public static void main(String[] args) {
        if (args.length == 1 && ("cli".equalsIgnoreCase(args[0])
                || "--cli".equalsIgnoreCase(args[0]))) {
            try {
                runShell(null);
            } catch (IOException e) {
                System.err.println("Ошибка ввода-вывода: " + e.getMessage());
                System.exit(2);
            }

            return;
        }
        if (args.length == 0) {
            try {
                runShell(null);
            } catch (IOException e) {
                System.err.println("Ошибка ввода-вывода: " + e.getMessage());
                System.exit(2);
            }
            return;
        }

        int exitCode;
        try {
            exitCode = runCommand(args);
        } catch (IOException e) {
            System.err.println("Ошибка ввода-вывода: " + e.getMessage());
            exitCode = 2;
        } catch (IllegalArgumentException e) {
            System.err.println("Ошибка: " + e.getMessage());
            exitCode = 2;
        }
        if (exitCode != 0) {
            System.exit(exitCode);
        }
    }

    private static void runShell(CompilerSession initialSession) throws IOException {
        CompilerSession currentSession = initialSession;
        if (currentSession != null) {
            printSessionCommands(currentSession);
        }
        System.out.println("JForge Compiler Studio " + VERSION);
        System.out.println("Здравствуйте! С чего начнем?");
        System.out.println("Введите help для списка команд, exit для выхода.");

        try (Scanner scanner = new Scanner(System.in)) {
        while (true) {
            System.out.print(connected ? "java> " : "java(disconnected)> ");
            if (!scanner.hasNextLine()) {
                break;
            }
            String line = scanner.nextLine().trim();
            if (line.isEmpty()) {
                continue;
            }

            currentSession = currentSession == null ? new CompilerSession() : currentSession;
            currentSession.commands.add(line);
            String[] args;
            try {
                args = splitCommand(line);
            } catch (IllegalArgumentException e) {
                System.out.println("Ошибка: " + e.getMessage());
                continue;
            }
            if (args.length == 0) {
                continue;
            }
            if ("exit".equalsIgnoreCase(args[0]) || "quit".equalsIgnoreCase(args[0])) {
                break;
            }
            if ("session".equalsIgnoreCase(args[0])) {
                try {
                    if (args.length != 2) {
                        throw new IllegalArgumentException("использование: session <номер>");
                    }
                    int sessionNumber = Integer.parseInt(args[1]);
                    CompilerSession selectedSession = findSession(loadSessions(), sessionNumber);
                    if (selectedSession == null) {
                        throw new IllegalArgumentException("сеанс №" + sessionNumber + " не найден.");
                    }
                    if (currentSession.number != selectedSession.number) {
                        String warning = saveSession(currentSession);
                        if (!warning.isEmpty()) {
                            System.out.println(warning);
                        }
                        selectedSession.active = true;
                        warning = saveSession(selectedSession);
                        if (!warning.isEmpty()) {
                            System.out.println(warning);
                        }
                        currentSession = selectedSession;
                    }
                    printSessionCommands(currentSession);
                } catch (IOException e) {
                    System.out.println("Ошибка ввода-вывода: " + e.getMessage());
                } catch (IllegalArgumentException e) {
                    System.out.println("Ошибка: " + e.getMessage());
                }
                continue;
            }
            try {
                runCommand(args);
            } catch (IOException e) {
                System.out.println("Ошибка ввода-вывода: " + e.getMessage());
            } catch (IllegalArgumentException e) {
                System.out.println("Ошибка: " + e.getMessage());
            }
        }
        }
        if (currentSession == null) {
            currentSession = new CompilerSession();
        }
        String storageWarning = saveSession(currentSession);
        if (!storageWarning.isEmpty()) {
            System.out.println(storageWarning);
        }
        System.out.println("Сеанс сохранен. История сеансов:");
        showSessionHistory();
    }

    private static String[] splitCommand(String line) {
        List<String> parts = new ArrayList<>();
        StringBuilder current = new StringBuilder();
        boolean quoted = false;
        char quote = 0;
        for (int i = 0; i < line.length(); i++) {
            char c = line.charAt(i);
            if ((c == '"' || c == '\'') && (!quoted || c == quote)) {
                if (quoted) {
                    quoted = false;
                } else {
                    quoted = true;
                    quote = c;
                }
            } else if (Character.isWhitespace(c) && !quoted) {
                if (current.length() > 0) {
                    parts.add(current.toString());
                    current.setLength(0);
                }
            } else {
                current.append(c);
            }
        }
        if (quoted) {
            throw new IllegalArgumentException("не закрыты кавычки в команде.");
        }
        if (current.length() > 0) {
            parts.add(current.toString());
        }
        return parts.toArray(String[]::new);
    }

    private static int runCommand(String[] args) throws IOException {
        if (args.length >= 4 && "java".equalsIgnoreCase(args[0])
                && "compiler".equalsIgnoreCase(args[1])) {
            args = Arrays.copyOfRange(args, 2, args.length);
        }
        String command = args[0].toLowerCase(Locale.ROOT);
        if ("help".equals(command) || "--help".equals(command) || "-h".equals(command)) {
            printHelp();
            return 0;
        }
        if ("reference".equals(command)) {
            if (args.length != 3 || !"knowledge".equalsIgnoreCase(args[1])
                    || !"base".equalsIgnoreCase(args[2])) {
                throw new IllegalArgumentException(
                        "использование: java compiler reference knowledge base");
            }
            showReferenceKnowledgeBase();
            return 0;
        }
        if ("gui".equals(command)) {
            if (args.length != 2 || !"swing".equalsIgnoreCase(args[1])) {
                throw new IllegalArgumentException("использование: java compiler gui swing");
            }
            if (GraphicsEnvironment.isHeadless()) {
                throw new IllegalArgumentException("GUI Swing недоступен в безоконной среде.");
            }
            SwingUtilities.invokeLater(compiler::showGuiSwingWithSplash);
            return 0;
        }
        if ("support".equals(command)) {
            if (args.length != 2 || !"center".equalsIgnoreCase(args[1])) {
                throw new IllegalArgumentException("использование: java compiler support center");
            }
            if (GraphicsEnvironment.isHeadless()) {
                throw new IllegalArgumentException("Служба поддержки недоступна в безоконной среде.");
            }
            try {
                SwingUtilities.invokeAndWait(() -> SupportCenterDialog.showDialog(null));
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IllegalArgumentException("Открытие окна службы поддержки было прервано.", e);
            } catch (InvocationTargetException e) {
                throw new IllegalArgumentException("Не удалось открыть окно службы поддержки: "
                        + e.getCause().getMessage(), e.getCause());
            }
            return 0;
        }
        if ("settings".equals(command)) {
            if (args.length != 1) {
                throw new IllegalArgumentException("использование: settings");
            }
            if (GraphicsEnvironment.isHeadless()) {
                throw new IllegalArgumentException("Окно настроек нельзя открыть в безоконной среде.");
            }
            CompilerSettings settings = loadCompilerSettings();
            try {
                SwingUtilities.invokeAndWait(() -> CompilerSettingsDialog.showDialog(settings));
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IllegalArgumentException("Открытие окна настроек было прервано.", e);
            } catch (InvocationTargetException e) {
                throw new IllegalArgumentException("Не удалось открыть окно настроек: "
                        + e.getCause().getMessage(), e.getCause());
            }
            return 0;
        }

        if ("ai".equals(command)) {
            if (args.length == 1) {
                openDukeAiChat();
                return 0;
            }
            return runDukeAiQuestion(args);
        }
        if ("connection".equals(command)) {
            if (args.length != 2 || !"database".equalsIgnoreCase(args[1])) {
                throw new IllegalArgumentException("использование: java compiler connection database");
            }
            if (GraphicsEnvironment.isHeadless()) {
                throw new IllegalArgumentException("Окно подключения нельзя открыть в безоконной среде.");
            }
            try {
                SwingUtilities.invokeAndWait(DatabaseConnectionDialog::showDialog);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IllegalArgumentException("Открытие окна подключения было прервано.", e);
            } catch (InvocationTargetException e) {
                throw new IllegalArgumentException("Не удалось открыть окно подключения: "
                        + e.getCause().getMessage(), e.getCause());
            }
            return 0;
        }
        if ("sql".equals(command)) {
            try {
                DatabaseConnectionDialog.restoreSavedConnection();
            } catch (SQLException | IOException | ReflectiveOperationException e) {
                throw new IllegalArgumentException(
                        "Не удалось восстановить сохраненное подключение к базе данных: " + e.getMessage(), e);
            }
            if (databaseConnection == null) {
                throw new IllegalArgumentException("база данных не подключена. Пожалуйста, подключите базу данных с помощью команды java compiler connection database.");
            }
            if (args.length == 1) {
                if (GraphicsEnvironment.isHeadless()) {
                    throw new IllegalArgumentException("SQL-консоль GUI недоступна в безоконной среде. Используйте sql --cli.");
                }
                SwingUtilities.invokeLater(SqlConsoleWindow::showWindow);
                return 0;
            }
            if (args.length == 2
                    && ("cli".equalsIgnoreCase(args[1])
                    || "--cli".equalsIgnoreCase(args[1])
                    || "-i".equalsIgnoreCase(args[1]))) {
                runSqlCli();
                return 0;
            }
            String sql = String.join(" ", Arrays.copyOfRange(args, 1, args.length)).trim();
            return executeSqlFromShell(sql);
        }
        if ("connect".equals(command)) {
            connected = true;
            System.out.println("Компилятор подключен. Для запуска введите команду java compiler.java");
            return 0;
        }
        if ("disconnect".equals(command)) {
            connected = false;
            System.out.println("Компилятор отключен.");
            return 0;
        }
        if ("status".equals(command)) {
            System.out.println("Состояние: " + (connected ? "подключен" : "отключен"));
            System.out.println("Версия: " + VERSION);
            return 0;
        }
        if ("history".equals(command) || "sessions".equals(command)) {
            showSessionHistory();
            return 0;
        }
        if ("session".equals(command)) {
            if (args.length != 2) {
                throw new IllegalArgumentException("использование: java compiler session <номер>");
            }
            int sessionNumber;
            try {
                sessionNumber = Integer.parseInt(args[1]);
            } catch (NumberFormatException e) {
                throw new IllegalArgumentException("номер сеанса должен быть целым числом.");
            }
            CompilerSession selectedSession = findSession(loadSessions(), sessionNumber);
            if (selectedSession == null) {
                throw new IllegalArgumentException("сеанс №" + sessionNumber + " не найден.");
            }
            runShell(selectedSession);
            return 0;
        }
        if ("packages".equals(command)) {
            return managePackages(args);
        }
        if ("results".equals(command) || "analyzer-results".equals(command)) {
            return showSavedResults(ANALYZER_RESULTS, "результаты анализаторов");
        }
        if ("debug-results".equals(command)) {
            return showSavedResults(DEBUG_RESULTS, "результаты Debug-отладки");
        }
        if ("analyzers".equals(command)) {
            if (!connected) {
                throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
            }
            if (args.length != 2) {
                throw new IllegalArgumentException("использование: analyzers <файл.java>");
            }
            return runTechnicalAnalyzers(validateSource(args[1]));
        }
        if ("classify".equals(command)) {
            if (!connected) {
                throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
            }
            if (args.length != 2) {
                throw new IllegalArgumentException("использование: classify <файл.java>");
            }
            return analyze(validateSource(args[1]), false, null, null, true);
        }
        if ("refactor".equals(command)) {
            if (!connected) {
                throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
            }
            return runRefactor(args);
        }
        if ("debug".equals(command)) {
            if (!connected) {
                throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
            }
            if (args.length < 2) {
                throw new IllegalArgumentException("использование: debug <файл.java> [-- <аргументы программы>]");
            }
            int separator = -1;
            for (int i = 2; i < args.length; i++) {
                if ("--".equals(args[i])) {
                    separator = i;
                    break;
                }
            }
            if ((separator < 0 && args.length > 2) || separator > 2) {
                throw new IllegalArgumentException("аргументы запуска указываются после --.");
            }
            return runDebug(validateSource(args[1]),
                    separator < 0 ? new String[0] : Arrays.copyOfRange(args, separator + 1, args.length));
        }
        if (!"analyze".equals(command) && !"check".equals(command) && !"tree".equals(command)
                && !"compile".equals(command) && !"fix".equals(command)) {
            throw new IllegalArgumentException("неизвестная команда '" + args[0] + "'. Используйте help, для вызова справки");
        }
        if (!connected) {
            throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
        }
        if (args.length < 2) {
            throw new IllegalArgumentException("укажите путь к Java-файлу.");
        }

        Path source = validateSource(args[1]);
        if ("fix".equals(command)) {
            formatSource(source);
            System.out.println("Безопасное форматирование применено: удалены пробелы в конце строк и добавлен финальный перевод строки.");
            return analyze(source, true, null);
        }
        if ("tree".equals(command)) {
            return analyze(source, true, null);
        }
        if ("compile".equals(command)) {
            Path outputDirectory = Paths.get(loadCompilerSettings().outputDirectory)
                    .toAbsolutePath().normalize();
            for (int i = 2; i < args.length; i++) {
                if ("--out".equals(args[i]) && i + 1 < args.length) {
                    outputDirectory = Paths.get(args[++i]).toAbsolutePath().normalize();
                } else {
                    throw new IllegalArgumentException("неизвестный параметр: " + args[i]);
                }
            }
            Files.createDirectories(outputDirectory);
            return analyze(source, false, outputDirectory, null, true);
        }
        for (int i = 2; i < args.length; i++) {
            if (!"--tree".equals(args[i])) {
                throw new IllegalArgumentException("неизвестный параметр: " + args[i]);
            }
        }
        return analyze(source, hasOption(args, "--tree"), null);
    }

    private static void showGuiSwingWithSplash() {
        BufferedImage splashImage;
        BufferedImage appIcon;
        try {
            splashImage = loadGuiSwingImage("gui-swing-splash.png");
            appIcon = loadGuiSwingImage("icon.png");
        } catch (IOException e) {
            System.err.println("Не удалось загрузить графику GUI Swing: " + e.getMessage());
            System.err.println("Возможно повреждена библиотека Java Swing или графика неправильно настроена. Обратитесь к службе поддержки");
            GuiSwingWindow.showWindow(null);
            return;
        }
        guiAppIcon = appIcon;

        Image scaledSplashImage = splashImage.getScaledInstance(640, 360, Image.SCALE_SMOOTH);
        JFrame splash = new JFrame();
        splash.setUndecorated(true);
        splash.setIconImage(appIcon);
         JPanel background = new JPanel(new BorderLayout()) {
            @Override
            protected void paintComponent(Graphics graphics) {
                super.paintComponent(graphics);
                graphics.drawImage(scaledSplashImage, 0, 0, this);
            }
        };
        JLabel loadingLabel = new JLabel("Загрузка...");
        loadingLabel.setForeground(Color.WHITE);
        loadingLabel.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 18));
        loadingLabel.setBorder(BorderFactory.createEmptyBorder(0, 20, 20, 0));
        background.add(loadingLabel, BorderLayout.SOUTH);
        splash.setContentPane(background);
        splash.setSize(640, 360);
        splash.setLocationRelativeTo(null);
        splash.setVisible(true);

        Timer timer = new Timer(5000, event -> {
            splash.dispose();
            GuiSwingWindow.showWindow(appIcon);
        });
        timer.setRepeats(false);
        timer.start();
    }

    private static BufferedImage loadGuiSwingImage(String fileName) throws IOException {
        String resourcePath = "/assets/" + fileName;
        URL resource = compiler.class.getResource(resourcePath);
        if (resource != null) {
            BufferedImage image = ImageIO.read(resource);
            if (image != null) {
                return image;
            }
            throw new IOException("неподдерживаемый формат изображения: " + resourcePath);
        }

        Path imagePath = Paths.get("assets", fileName);
        if (Files.isRegularFile(imagePath)) {
            BufferedImage image = ImageIO.read(imagePath.toFile());
            if (image != null) {
                return image;
            }
        }
        throw new IOException("не найден ресурс " + resourcePath + " (ожидался файл "
                + imagePath.toAbsolutePath() + ")");
    }

    private static void applyGuiAppIcon(JFrame frame) {
        if (guiAppIcon != null) {
            frame.setIconImage(guiAppIcon);
        }
    }

    private static void runSqlCli() throws IOException {
        System.out.println("SQL CLI. Введите SQL-запрос или help, exit для выхода.");
        try (Scanner scanner = new Scanner(System.in, StandardCharsets.UTF_8.name())) {
            while (true) {
                System.out.print("sql> ");
                if (!scanner.hasNextLine()) {
                    break;
                }
                String sql = scanner.nextLine().trim();
                if (sql.isEmpty()) {
                    continue;
                }
                if ("exit".equalsIgnoreCase(sql) || "quit".equalsIgnoreCase(sql)
                        || "\\q".equalsIgnoreCase(sql)) {
                    break;
                }
                if ("help".equalsIgnoreCase(sql) || "\\?".equalsIgnoreCase(sql)) {
                    System.out.println("Введите SQL-запрос и нажмите Enter.");
                    System.out.println("Команды: help, exit, quit, \\q.");
                    continue;
                }
                try {
                    executeSqlFromShell(sql);
                } catch (IllegalArgumentException e) {
                    System.out.println("Ошибка: " + e.getMessage());
                }
            }
        }
    }

    private static int executeSqlFromShell(String sql) {
        if (sql.isEmpty()) {
            throw new IllegalArgumentException("укажите SQL-запрос.");
        }
        try (Statement statement = databaseConnection.createStatement()) {
            boolean hasResultSet = statement.execute(sql);
            int statementIndex = 1;
            while (true) {
                if (hasResultSet) {
                    try (ResultSet resultSet = statement.getResultSet()) {
                        printResultSet(resultSet, System.out);
                    }
                } else {
                    int updateCount = statement.getUpdateCount();
                    if (updateCount >= 0) {
                        System.out.println("Запрос " + statementIndex + ": затронуто строк: " + updateCount);
                    }
                }
                if (!statement.getMoreResults()) {
                    if (statement.getUpdateCount() == -1) {
                        break;
                    }
                    hasResultSet = false;
                    statementIndex++;
                    continue;
                }
                hasResultSet = true;
                statementIndex++;
                if (statement.getResultSet() == null) {
                    break;
                }
            }
            return 0;
        } catch (SQLException e) {
            throw new IllegalArgumentException("Ошибка выполнения SQL: " + e.getMessage(), e);
        }
    }

    private static void printResultSet(ResultSet resultSet, java.io.PrintStream output) throws SQLException {
        ResultSetMetaData metaData = resultSet.getMetaData();
        int columnCount = metaData.getColumnCount();
        StringBuilder header = new StringBuilder();
        for (int i = 1; i <= columnCount; i++) {
            if (i > 1) {
                header.append(" | ");
            }
            header.append(metaData.getColumnLabel(i));
        }
        output.println(header);
        output.println("-".repeat(Math.max(1, header.length())));
        int rowCount = 0;
        while (resultSet.next() && rowCount < 1000) {
            StringBuilder row = new StringBuilder();
            for (int i = 1; i <= columnCount; i++) {
                if (i > 1) {
                    row.append(" | ");
                }
                row.append(String.valueOf(resultSet.getObject(i)));
            }
            output.println(row);
            rowCount++;
        }
        output.println("Строк показано: " + rowCount);
    }

    private static Path validateSource(String fileName) {
        Path source = Paths.get(fileName).toAbsolutePath().normalize();
        if (!Files.exists(source) || !Files.isRegularFile(source)) {
            throw new IllegalArgumentException("файл не найден: " + source);
        }
        if (!source.getFileName().toString().toLowerCase(Locale.ROOT).endsWith(".java")) {
            throw new IllegalArgumentException("поддерживаются Java-файлы и Java-скрипты с расширением .java.");
        }
        return source;
    }

    private static int managePackages(String[] args) throws IOException {
        if (args.length == 1 || "list".equalsIgnoreCase(args[1]) || "status".equalsIgnoreCase(args[1])) {
            Path project = Paths.get(".").toAbsolutePath().normalize();
            System.out.println("Менеджеры Java-пакетов в проекте " + project + ":");
            printManagerFile(project, "pom.xml", "Maven");
            printManagerFile(project, "build.gradle", "Gradle");
            printManagerFile(project, "build.gradle.kts", "Gradle Kotlin DSL");
            printManagerFile(project, "mvnw", "Maven Wrapper");
            printManagerFile(project, "mvnw.cmd", "Maven Wrapper (Windows)");
            printManagerFile(project, "gradlew", "Gradle Wrapper");
            printManagerFile(project, "gradlew.bat", "Gradle Wrapper (Windows)");
            System.out.println("Команды: packages maven <аргументы Maven> | packages gradle <аргументы Gradle>");
            return 0;
        }

        String manager = args[1].toLowerCase(Locale.ROOT);
        if (!"maven".equals(manager) && !"gradle".equals(manager)) {
            throw new IllegalArgumentException("использование: packages [list|status|maven|gradle] [аргументы менеджера]");
        }
        if (args.length < 3) {
            throw new IllegalArgumentException("укажите команду менеджера, например packages maven dependency:tree.");
        }

        List<String> command = new ArrayList<>();
        command.add("maven".equals(manager) ? "mvn" : "gradle");
        command.addAll(Arrays.asList(args).subList(2, args.length));
        System.out.println("Запуск менеджера пакетов: " + manager);
        Process process = new ProcessBuilder(command).redirectErrorStream(true).start();
        try {
            try (BufferedReader reader = new BufferedReader(
                    new InputStreamReader(process.getInputStream(), StandardCharsets.UTF_8))) {
                String outputLine;
                while ((outputLine = reader.readLine()) != null) {
                    System.out.println(outputLine);
                }
            }
            return process.waitFor();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            process.destroyForcibly();
            throw new IOException("ожидание команды менеджера пакетов было прервано.", e);
        }
    }

    private static void printManagerFile(Path project, String fileName, String label) {
        Path managerFile = project.resolve(fileName);
        if (Files.exists(managerFile)) {
            System.out.println("  " + label + ": " + managerFile);
        }
    }

    private static int showSavedResults(Path resultsFile, String title) throws IOException {
        if (!Files.isRegularFile(resultsFile)) {
            System.out.println("Сохраненные " + title + " не найдены. Сначала выполните соответствующую команду.");
            return 1;
        }
        System.out.println(new String(Files.readAllBytes(resultsFile), StandardCharsets.UTF_8));
        return 0;
    }

    private static int runTechnicalAnalyzers(Path source) throws IOException {
        JavaCompiler javaCompiler = ToolProvider.getSystemJavaCompiler();
        if (javaCompiler == null) {
            System.err.println("Не найден компилятор JDK. Установите JDK и проверьте PATH.");
            return 2;
        }

        String sourceText = new String(Files.readAllBytes(source), StandardCharsets.UTF_8).replace("\uFEFF", "");
        DiagnosticCollector<JavaFileObject> diagnostics = new DiagnosticCollector<>();
        StandardJavaFileManager fileManager = javaCompiler.getStandardFileManager(
                diagnostics, Locale.ROOT, StandardCharsets.UTF_8);
        TechnicalMetricsScanner metrics = new TechnicalMetricsScanner();
        try {
            JavaFileObject sourceObject = createSourceFileObject(source);
            List<String> options = compilerOptions(loadCompilerSettings());
            JavacTask task = (JavacTask) javaCompiler.getTask(
                    null, fileManager, diagnostics, options, null, Arrays.asList(sourceObject));
            for (CompilationUnitTree unit : task.parse()) {
                metrics.scan(unit, null);
            }
            task.analyze();
        } finally {
            fileManager.close();
        }

        StringBuilder report = new StringBuilder();
        report.append("Технический анализ Java-файла: ").append(source).append('\n');
        report.append("Время анализа: ").append(Instant.now()).append('\n');
        report.append("Размер: ").append(Files.size(source)).append(" байт\n");
        report.append("Строки: ").append(countSourceLines(sourceText)).append('\n');
        report.append("Импорты: ").append(metrics.imports).append('\n');
        report.append("Классы/интерфейсы/перечисления: ").append(metrics.classes).append('\n');
        report.append("Методы и конструкторы: ").append(metrics.methods).append('\n');
        report.append("Объявления переменных: ").append(metrics.variables).append('\n');
        report.append("Условия и ветвления: ").append(metrics.branches).append('\n');
        report.append("Циклы: ").append(metrics.loops).append('\n');
        report.append("Вызовы методов: ").append(metrics.invocations).append('\n');
        report.append("Маркеры TODO/FIXME: ").append(countMatches(sourceText, "\\b(?:TODO|FIXME)\\b")).append('\n');
        report.append("Диагностика компилятора:\n");
        report.append(formatDiagnostics(diagnostics.getDiagnostics()));
        report.append("Уровень ветвления (приближенно): ").append(metrics.branches + metrics.loops).append('\n');
        report.append("Примечание: показатели структуры вычисляются по AST; анализ не заменяет тестирование и ревью.\n");

        Files.write(ANALYZER_RESULTS, report.toString().getBytes(StandardCharsets.UTF_8));
        System.out.print(report.toString());
        System.out.println("Результат сохранен в: " + ANALYZER_RESULTS.toAbsolutePath().normalize());
        return countErrors(diagnostics) == 0 ? 0 : 1;
    }

    private static int countMatches(String text, String regex) {
        Matcher matcher = Pattern.compile(regex).matcher(text);
        int count = 0;
        while (matcher.find()) {
            count++;
        }
        return count;
    }

    private static int countSourceLines(String text) {
        if (text.isEmpty()) {
            return 0;
        }
        int lines = 0;
        for (int i = 0; i < text.length(); i++) {
            if (text.charAt(i) == '\n') {
                lines++;
            } else if (text.charAt(i) == '\r' && (i + 1 == text.length() || text.charAt(i + 1) != '\n')) {
                lines++;
            }
        }
        char last = text.charAt(text.length() - 1);
        if (last != '\n' && last != '\r') {
            lines++;
        }
        return lines;
    }

    private static int runDebug(Path source, String[] programArgs) throws IOException {
        Path outputDirectory = Paths.get(loadCompilerSettings().outputDirectory, "debug")
                .toAbsolutePath().normalize();
        Files.createDirectories(outputDirectory);
        System.out.println("Начинается сборка, проверка синтаксиса и компиляция перед запуском Debug...");
        StringBuilder diagnosticsReport = new StringBuilder();
        if (analyze(source, false, outputDirectory, diagnosticsReport, true) != 0) {
            String report = "Debug не запущен. Возможно сборка, проверка синтаксиса или компиляция завершилась ошибкой.\n"
                    + diagnosticsReport.toString()
                    + "Рекомендация: исправьте ошибки выше и повторите команду debug.\n";
            Files.write(DEBUG_RESULTS, report.getBytes(StandardCharsets.UTF_8));
            System.out.println("Debug не запущен. Подробные причины и советы указаны выше и сохранены в "
                    + DEBUG_RESULTS.toAbsolutePath().normalize());
            return 1;
        }

        String sourceText = new String(Files.readAllBytes(source), StandardCharsets.UTF_8).replace("\uFEFF", "");
        Matcher packageMatcher = Pattern.compile("(?m)^\\s*package\\s+([\\w.]+)\\s*;")
                .matcher(sourceText);
        String className = source.getFileName().toString();
        className = className.substring(0, className.length() - ".java".length());
        if (packageMatcher.find()) {
            className = packageMatcher.group(1) + "." + className;
        }

        String javaExecutable = Paths.get(System.getProperty("java.home"), "bin",
                isWindows() ? "java.exe" : "java").toString();
        List<String> command = new ArrayList<>();
        command.add(javaExecutable);
        command.add("-ea");
        command.add("-cp");
        command.add(outputDirectory.toString());
        command.add(className);
        command.addAll(Arrays.asList(programArgs));

        System.out.println("Запускается откладка...");
        Instant started = Instant.now();
        long startNanos = System.nanoTime();
        Process process;
        try {
            process = new ProcessBuilder(command).inheritIO().start();
        } catch (IOException e) {
            String report = """
                    Debug не запущен: не удалось запустить Java-процесс.
                    Причина: %s
                    Совет: проверьте наличие JDK/JRE, доступность java и корректность собранного класса.
                    """.formatted(e.getMessage());
            Files.write(DEBUG_RESULTS, report.getBytes(StandardCharsets.UTF_8));
            System.err.print(report);
            return 1;
        }
        int exitCode;
        try {
            exitCode = process.waitFor();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            process.destroyForcibly();
            throw new IOException("ожидание Debug-запуска было прервано.", e);
        }

        StringBuilder report = new StringBuilder();
        report.append("Результаты Debug-отладки\n");
        report.append("Файл: ").append(source).append('\n');
        report.append("Класс: ").append(className).append('\n');
        report.append("Начало запуска: ").append(started).append('\n');
        report.append("Длительность: ").append(TimeUnit.NANOSECONDS.toMillis(
                System.nanoTime() - startNanos)).append(" мс\n");
        report.append("Статус: процесс завершен\n");
        report.append("Код завершения: ").append(exitCode).append('\n');
        report.append("Вывод программы передавался напрямую в терминал.\n");
        Files.write(DEBUG_RESULTS, report.toString().getBytes(StandardCharsets.UTF_8));
        System.out.print(report.toString());
        System.out.println("Полный отчет сохранен в: " + DEBUG_RESULTS.toAbsolutePath().normalize());
        return exitCode == 0 ? 0 : 1;
    }

    private static boolean isWindows() {
        return System.getProperty("os.name").toLowerCase(Locale.ROOT).contains("win");
    }

    private static final class TechnicalMetricsScanner extends TreeScanner<Void, Void> {
        private int imports;
        private int classes;
        private int methods;
        private int variables;
        private int branches;
        private int loops;
        private int invocations;

        @Override
        public Void visitImport(com.sun.source.tree.ImportTree tree, Void unused) {
            imports++;
            return super.visitImport(tree, unused);
        }

        @Override
        public Void visitClass(com.sun.source.tree.ClassTree tree, Void unused) {
            classes++;
            return super.visitClass(tree, unused);
        }

        @Override
        public Void visitMethod(com.sun.source.tree.MethodTree tree, Void unused) {
            methods++;
            return super.visitMethod(tree, unused);
        }

        @Override
        public Void visitVariable(com.sun.source.tree.VariableTree tree, Void unused) {
            variables++;
            return super.visitVariable(tree, unused);
        }

        @Override
        public Void visitIf(com.sun.source.tree.IfTree tree, Void unused) {
            branches++;
            return super.visitIf(tree, unused);
        }

        @Override
        public Void visitSwitch(com.sun.source.tree.SwitchTree tree, Void unused) {
            branches++;
            return super.visitSwitch(tree, unused);
        }

        @Override
        public Void visitSwitchExpression(com.sun.source.tree.SwitchExpressionTree tree, Void unused) {
            branches++;
            return super.visitSwitchExpression(tree, unused);
        }

        @Override
        public Void visitConditionalExpression(com.sun.source.tree.ConditionalExpressionTree tree, Void unused) {
            branches++;
            return super.visitConditionalExpression(tree, unused);
        }

        @Override
        public Void visitForLoop(com.sun.source.tree.ForLoopTree tree, Void unused) {
            loops++;
            return super.visitForLoop(tree, unused);
        }

        @Override
        public Void visitEnhancedForLoop(com.sun.source.tree.EnhancedForLoopTree tree, Void unused) {
            loops++;
            return super.visitEnhancedForLoop(tree, unused);
        }

        @Override
        public Void visitWhileLoop(com.sun.source.tree.WhileLoopTree tree, Void unused) {
            loops++;
            return super.visitWhileLoop(tree, unused);
        }

        @Override
        public Void visitDoWhileLoop(com.sun.source.tree.DoWhileLoopTree tree, Void unused) {
            loops++;
            return super.visitDoWhileLoop(tree, unused);
        }

        @Override
        public Void visitMethodInvocation(com.sun.source.tree.MethodInvocationTree tree, Void unused) {
            invocations++;
            return super.visitMethodInvocation(tree, unused);
        }
    }

    private static boolean hasOption(String[] args, String option) {
        for (String arg : args) {
            if (option.equals(arg)) {
                return true;
            }
        }
        return false;
    }

    private static int analyze(Path source, boolean showTree, Path outputDirectory) throws IOException {
        return analyze(source, showTree, outputDirectory, null, false);
    }

    private static int analyze(Path source, boolean showTree, Path outputDirectory,
                               StringBuilder capturedDiagnostics, boolean showClassifications) throws IOException {
        JavaCompiler javaCompiler = ToolProvider.getSystemJavaCompiler();
        if (javaCompiler == null) {
            System.err.println("Не удалось найти JDK. Попробуйте установить  JDK и проверьте PATH.");
            return 2;
        }

        DiagnosticCollector<JavaFileObject> diagnostics = new DiagnosticCollector<>();
        CompilerSettings settings = loadCompilerSettings();
        try (StandardJavaFileManager fileManager = javaCompiler.getStandardFileManager(
                diagnostics, Locale.ROOT, StandardCharsets.UTF_8)) {
            JavaFileObject unit = createSourceFileObject(source);
            Iterable<? extends JavaFileObject> units = Arrays.asList(unit);
            List<String> options = compilerOptions(settings);
            if (outputDirectory != null) {
                options.add("-d");
                options.add(outputDirectory.toString());
            }

            JavacTask task = (JavacTask) javaCompiler.getTask(
                    null, fileManager, diagnostics, options, null, units);
            List<CompilationUnitTree> parsedUnits = new ArrayList<>();
            for (CompilationUnitTree parsedUnit : task.parse()) {
                parsedUnits.add(parsedUnit);
            }
            if (showTree) {
                Trees trees = Trees.instance(task);
                for (CompilationUnitTree parsedUnit : parsedUnits) {
                    System.out.println("Структурное дерево: " + source.getFileName());
                    new AstPrinter(parsedUnit, trees.getSourcePositions()).scan(parsedUnit, 0);
                }
            }
            task.analyze();
            if (showClassifications && countErrors(diagnostics) == 0) {
                Trees trees = Trees.instance(task);
                for (CompilationUnitTree parsedUnit : parsedUnits) {
                    TypeClassificationScanner classifier = new TypeClassificationScanner(parsedUnit, trees);
                    classifier.scan(parsedUnit, null);
                    System.out.print(classifier.getClassifications());
                }
            }
            if (outputDirectory != null && countErrors(diagnostics) == 0) {
                task.generate();
            }
        }

        String formattedDiagnostics = formatDiagnostics(diagnostics.getDiagnostics());
        System.out.print(formattedDiagnostics);
        if (capturedDiagnostics != null) {
            capturedDiagnostics.append(formattedDiagnostics);
        }
        long errors = countErrors(diagnostics);
        if (errors == 0) {
            System.out.println(outputDirectory == null
                    ? "Проверка завершена: ошибок компиляции не найдено."
                    : "Компиляция завершена. Классы сохранены в: " + outputDirectory);
            return 0;
        }
        System.out.println("Проверка завершена: ошибок: " + errors + ".");
        return 1;
    }

    private static JavaFileObject createSourceFileObject(Path source) throws IOException {
        final String sourceText = new String(Files.readAllBytes(source), StandardCharsets.UTF_8);
        final String normalized = sourceText.replace("\uFEFF", "");
        return new SimpleJavaFileObject(source.toUri(), JavaFileObject.Kind.SOURCE) {
            @Override
            public CharSequence getCharContent(boolean ignoreEncodingErrors) {
                return normalized;
            }
        };
    }

    private static List<String> compilerOptions(CompilerSettings settings) {
        List<String> options = new ArrayList<>();
        options.add("-proc:none");
        if (settings.lintEnabled) {
            options.add("-Xlint:all");
        }
        options.add("-encoding");
        options.add("UTF-8");
        if (!settings.release.isEmpty()) {
            options.add("--release");
            options.add(settings.release);
        }
        return options;
    }

    private static CompilerSettings loadCompilerSettings() throws IOException {
        CompilerSettings settings = new CompilerSettings();
        if (Files.isRegularFile(COMPILER_SETTINGS)) {
            Properties properties = new Properties();
            try (InputStream input = Files.newInputStream(COMPILER_SETTINGS)) {
                properties.load(input);
            }
            settings.outputDirectory = properties.getProperty("outputDirectory", settings.outputDirectory).trim();
            settings.release = properties.getProperty("release", settings.release).trim();
            String lintEnabled = properties.getProperty("lintEnabled", Boolean.toString(settings.lintEnabled));
            if (!"true".equalsIgnoreCase(lintEnabled) && !"false".equalsIgnoreCase(lintEnabled)) {
                throw new IOException("Некорректное значение lintEnabled в " + COMPILER_SETTINGS + ".");
            }
            settings.lintEnabled = Boolean.parseBoolean(lintEnabled);
            String dontShowGuiExitConfirmation = properties.getProperty(
                    "dontShowGuiExitConfirmation",
                    Boolean.toString(settings.dontShowGuiExitConfirmation));
            if (!"true".equalsIgnoreCase(dontShowGuiExitConfirmation)
                    && !"false".equalsIgnoreCase(dontShowGuiExitConfirmation)) {
                throw new IOException(
                        "Некорректное значение dontShowGuiExitConfirmation в " + COMPILER_SETTINGS + ".");
            }
            settings.dontShowGuiExitConfirmation = Boolean.parseBoolean(dontShowGuiExitConfirmation);
        }
        validateCompilerSettings(settings);
        return settings;
    }

    private static void saveCompilerSettings(CompilerSettings settings) throws IOException {
        validateCompilerSettings(settings);
        Properties properties = new Properties();
        properties.setProperty("outputDirectory", settings.outputDirectory);
        properties.setProperty("release", settings.release);
        properties.setProperty("lintEnabled", Boolean.toString(settings.lintEnabled));
        properties.setProperty("dontShowGuiExitConfirmation",
                Boolean.toString(settings.dontShowGuiExitConfirmation));
        Files.createDirectories(COMPILER_SETTINGS.getParent());
        try (OutputStream output = Files.newOutputStream(COMPILER_SETTINGS)) {
            properties.store(output, "JForge Compiler Studio settings");
        }
    }

    private static void validateCompilerSettings(CompilerSettings settings) throws IOException {
        if (settings.outputDirectory.trim().isEmpty()) {
            throw new IOException("Каталог выходных файлов не может быть пустым.");
        }
        if (!settings.release.isEmpty() && !settings.release.matches("\\d+")) {
            throw new IOException("Целевая версия Java должна быть пустой или состоять из цифр.");
        }
    }

    private static long countErrors(DiagnosticCollector<JavaFileObject> diagnostics) {
        long count = 0;
        for (Diagnostic<? extends JavaFileObject> diagnostic : diagnostics.getDiagnostics()) {
            if (diagnostic.getKind() == Diagnostic.Kind.ERROR) {
                count++;
            }
        }
        return count;
    }

    private static String formatDiagnostics(List<Diagnostic<? extends JavaFileObject>> diagnostics) {
        StringBuilder report = new StringBuilder();
        if (diagnostics.isEmpty()) {
            return "Диагностика: замечаний нет.\n";
        }
        long errors = 0;
        long warnings = 0;
        long messages = 0;
        for (Diagnostic<? extends JavaFileObject> diagnostic : diagnostics) {
            String severity = switch (diagnostic.getKind()) {
                case ERROR -> {
                    errors++;
                    yield "ОШИБКА";
                }
                case WARNING, MANDATORY_WARNING -> {
                    warnings++;
                    yield "ПРЕДУПРЕЖДЕНИЕ";
                }
                default -> {
                    messages++;
                    yield "СООБЩЕНИЕ";
                }
            };
            String file = diagnostic.getSource() == null
                    ? "<компилятор>" : Paths.get(diagnostic.getSource().toUri()).getFileName().toString();
            report.append(severity).append(" [").append(file).append(":")
                    .append(diagnostic.getLineNumber()).append(":").append(diagnostic.getColumnNumber())
                    .append("]: ").append(diagnostic.getMessage(Locale.forLanguageTag("ru"))).append('\n');
            String advice = recommendation(diagnostic.getMessage(Locale.ROOT));
            if (advice.isEmpty()) {
                advice = diagnostic.getKind() == Diagnostic.Kind.ERROR
                        ? "Проверьте указанную строку и ближайший к ней код; сверьте сообщение компилятора с объявлением, типами и импортами."
                        : "Проверьте, не указывает ли предупреждение на потенциальную ошибку или устаревший код.";
            }
            report.append("  Совет: ").append(advice).append('\n');
        }
        report.append("Итого диагностики: ошибок: ").append(errors)
                .append(", предупреждений: ").append(warnings)
                .append(", сообщений: ").append(messages).append(".\n");
        return report.toString();
    }

    private static String recommendation(String message) {
        String lower = message.toLowerCase(Locale.ROOT);
        if (lower.contains("cannot find symbol")) {
            return "Проверьте написание имени, объявление переменной/метода и необходимые import.";
        } else if (lower.contains("';' expected")) {
            return "Добавьте точку с запятой в указанном месте или проверьте предыдущую строку.";
        } else if (lower.contains("')' expected") || lower.contains("'}' expected")) {
            return "Добавьте пропущенную закрывающую скобку и проверьте парность скобок в этом выражении.";
        } else if (lower.contains("reached end of file while parsing")) {
            return "Проверьте парные фигурные скобки и завершенность последнего выражения.";
        } else if (lower.contains("illegal start") || lower.contains("not a statement")) {
            return "Проверьте синтаксис в этой и предыдущей строках: часто причина — лишний или пропущенный знак.";
        } else if (lower.contains("incompatible types")) {
            return "Сверьте типы присваивания и возвращаемого значения; при необходимости выполните явное преобразование.";
        } else if (lower.contains("does not exist")) {
            return "Проверьте имя пакета или класса, import и наличие зависимости в classpath.";
        } else if (lower.contains("no suitable method") || lower.contains("cannot be applied")) {
            return "Сверьте количество и типы аргументов с объявлением метода и доступными перегрузками.";
        } else if (lower.contains("has private access") || lower.contains("is not public")) {
            return "Проверьте модификатор доступа и используйте доступный публичный API.";
        } else if (lower.contains("unreported exception")) {
            return "Обработайте исключение блоком try/catch либо добавьте его в объявление throws.";
        } else if (lower.contains("duplicate class")) {
            return "Проверьте имя класса и package: в одном пакете не должно быть повторных объявлений этого класса.";
        } else if (lower.contains("should be declared in a file named")) {
            return "Переименуйте файл так, чтобы его имя совпадало с именем public-класса.";
        } else if (lower.contains("cannot find class file")) {
            return "Проверьте classpath и убедитесь, что необходимые классы собраны и доступны компилятору.";
        } else if (lower.contains("is never used") || lower.contains("is not used")) {
            return "Удалите неиспользуемое объявление либо используйте его по назначению.";
        } else if (lower.contains("might not have been initialized")) {
            return "Присвойте переменной значение при объявлении или во всех ветвях до ее использования.";
        } else if (lower.contains("deprecated")) {
            return "Замените устаревший API на рекомендованный аналог из документации Java.";
        } else if (lower.contains("unchecked") || lower.contains("unsafe operations")) {
            return "Проверьте параметры типов и добавьте корректную типизацию вместо raw types.";
        }
        return "";
    }

    private static void formatSource(Path source) throws IOException {
        byte[] bytes = Files.readAllBytes(source);
        String content = new String(bytes, StandardCharsets.UTF_8);
        String newline = content.contains("\r\n") ? "\r\n" : "\n";
        String[] lines = content.split("\\r?\\n", -1);
        StringBuilder formatted = new StringBuilder();
        int lineCount = lines.length;
        if (lineCount > 0 && lines[lineCount - 1].isEmpty()) {
            lineCount--;
        }
        for (int i = 0; i < lineCount; i++) {
            formatted.append(lines[i].replaceAll("[\\t ]+$", ""));
            formatted.append(newline);
        }
        if (lineCount == 0) {
            formatted.append(newline);
        }
        Files.write(source, formatted.toString().getBytes(StandardCharsets.UTF_8));
    }

    private static int runRefactor(String[] args) throws IOException {
        if (args.length < 3) {
            throw new IllegalArgumentException(
                    "использование: refactor <rename|extract-variable|extract-method|organize-imports|format> ...");
        }
        String operation = args[1].toLowerCase(Locale.ROOT);
        if ("rename".equals(operation)) {
            if (args.length != 5) {
                throw new IllegalArgumentException(
                        "использование: refactor rename <файл.java> <старое_имя> <новое_имя>");
            }
            Path source = validateSource(args[2]);
            String oldName = args[3];
            String newName = args[4];
            if (!oldName.matches("[A-Za-z_$][A-Za-z0-9_$]*")
                    || !newName.matches("[A-Za-z_$][A-Za-z0-9_$]*")) {
                throw new IllegalArgumentException("имена должны быть корректными Java-идентификаторами.");
            }
            String before = readUtf8(source);
            String after = replaceJavaIdentifiers(before, oldName, newName);
            if (before.equals(after)) {
                System.out.println("Идентификатор '" + oldName + "' в файле не найден.");
                return 0;
            }
            Files.write(source, after.getBytes(StandardCharsets.UTF_8));
            System.out.println("Переименование применено: " + oldName + " -> " + newName);
            return analyze(source, false, null);
        }
        if ("extract-variable".equals(operation)) {
            if (args.length != 5) {
                throw new IllegalArgumentException(
                        "использование: refactor extract-variable <файл.java> <имя> <выражение>");
            }
            Path source = validateSource(args[2]);
            String name = args[3];
            String expression = args[4];
            if (!name.matches("[A-Za-z_$][A-Za-z0-9_$]*")) {
                throw new IllegalArgumentException("имя переменной должно быть корректным Java-идентификатором.");
            }
            String text = readUtf8(source);
            int expressionStart = findCodeText(text, expression);
            if (expressionStart < 0) {
                throw new IllegalArgumentException("выражение не найдено вне комментариев и строк.");
            }
            int lineStart = text.lastIndexOf('\n', expressionStart);
            lineStart = lineStart < 0 ? 0 : lineStart + 1;
            String indent = "";
            for (int i = lineStart; i < expressionStart && i < text.length(); i++) {
                char c = text.charAt(i);
                if (c == ' ' || c == '\t') {
                    indent += c;
                } else {
                    break;
                }
            }
            String newline = text.contains("\r\n") ? "\r\n" : "\n";
            String declaration = indent + "var " + name + " = " + expression + ";" + newline;
            text = text.substring(0, lineStart) + declaration + text.substring(lineStart);
            int originalOccurrence = expressionStart + declaration.length();
            text = text.substring(0, originalOccurrence) + name
                    + text.substring(originalOccurrence + expression.length());
            Files.write(source, text.getBytes(StandardCharsets.UTF_8));
            System.out.println("Переменная '" + name + "' извлечена из выражения.");
            return analyze(source, false, null);
        }
        if ("extract-method".equals(operation)) {
            if (args.length != 6) {
                throw new IllegalArgumentException(
                        "использование: refactor extract-method <файл.java> <первая_строка> <последняя_строка> <имя>");
            }
            Path source = validateSource(args[2]);
            int firstLine = Integer.parseInt(args[3]);
            int lastLine = Integer.parseInt(args[4]);
            String methodName = args[5];
            if (!methodName.matches("[A-Za-z_$][A-Za-z0-9_$]*")) {
                throw new IllegalArgumentException("имя метода должно быть корректным Java-идентификатором.");
            }
            extractMethod(source, firstLine, lastLine, methodName);
            System.out.println("Метод '" + methodName + "' извлечен.");
            return analyze(source, false, null);
        }
        if ("organize-imports".equals(operation)) {
            if (args.length != 3) {
                throw new IllegalArgumentException("использование: refactor organize-imports <файл.java>");
            }
            Path source = validateSource(args[2]);
            organizeImports(source);
            System.out.println("Импорты отсортированы и неиспользуемые удалены.");
            return analyze(source, false, null);
        }
        if ("format".equals(operation)) {
            if (args.length != 3) {
                throw new IllegalArgumentException("использование: refactor format <файл.java>");
            }
            Path source = validateSource(args[2]);
            formatSource(source);
            System.out.println("Форматирование применено.");
            return analyze(source, false, null);
        }
        throw new IllegalArgumentException("неизвестная операция рефакторинга: " + operation);
    }

    private static String readUtf8(Path source) throws IOException {
        return new String(Files.readAllBytes(source), StandardCharsets.UTF_8).replace("\uFEFF", "");
    }

    private static String replaceJavaIdentifiers(String text, String oldName, String newName) {
        StringBuilder result = new StringBuilder(text.length());
        int i = 0;
        while (i < text.length()) {
            char c = text.charAt(i);
            if (c == '/' && i + 1 < text.length() && text.charAt(i + 1) == '/') {
                int end = text.indexOf('\n', i);
                end = end < 0 ? text.length() : end;
                result.append(text, i, end);
                i = end;
            } else if (c == '/' && i + 1 < text.length() && text.charAt(i + 1) == '*') {
                int end = text.indexOf("*/", i + 2);
                end = end < 0 ? text.length() : end + 2;
                result.append(text, i, end);
                i = end;
            } else if (c == '"' || c == '\'') {
                char quote = c;
                int start = i++;
                if (quote == '"' && i + 2 < text.length() && text.charAt(i) == '"' && text.charAt(i + 1) == '"') {
                    i += 2;
                    int end = text.indexOf("\"\"\"", i);
                    end = end < 0 ? text.length() : end + 3;
                    result.append(text, start, end);
                    i = end;
                } else {
                    boolean escaped = false;
                    while (i < text.length()) {
                        char current = text.charAt(i++);
                        if (escaped) {
                            escaped = false;
                        } else if (current == '\\') {
                            escaped = true;
                        } else if (current == quote) {
                            break;
                        }
                    }
                    result.append(text, start, i);
                }
            } else if (Character.isJavaIdentifierStart(c)) {
                int start = i++;
                while (i < text.length() && Character.isJavaIdentifierPart(text.charAt(i))) {
                    i++;
                }
                String identifier = text.substring(start, i);
                result.append(identifier.equals(oldName) ? newName : identifier);
            } else {
                result.append(c);
                i++;
            }
        }
        return result.toString();
    }

    private static int findCodeText(String text, String value) {
        int searchFrom = 0;
        while (searchFrom < text.length()) {
            int index = text.indexOf(value, searchFrom);
            if (index < 0) {
                return -1;
            }
            if (!isInsideCommentOrString(text, index)) {
                return index;
            }
            searchFrom = index + value.length();
        }
        return -1;
    }

    private static boolean isInsideCommentOrString(String text, int position) {
        boolean lineComment = false;
        boolean blockComment = false;
        char quote = 0;
        boolean escaped = false;
        for (int i = 0; i < position; i++) {
            char c = text.charAt(i);
            if (lineComment) {
                if (c == '\n') {
                    lineComment = false;
                }
            } else if (blockComment) {
                if (c == '*' && i + 1 < position && text.charAt(i + 1) == '/') {
                    blockComment = false;
                    i++;
                }
            } else if (quote != 0) {
                if (escaped) {
                    escaped = false;
                } else if (c == '\\') {
                    escaped = true;
                } else if (c == quote) {
                    quote = 0;
                }
            } else if (c == '/' && i + 1 < position && text.charAt(i + 1) == '/') {
                lineComment = true;
                i++;
            } else if (c == '/' && i + 1 < position && text.charAt(i + 1) == '*') {
                blockComment = true;
                i++;
            } else if (c == '"' || c == '\'') {
                quote = c;
            }
        }
        return lineComment || blockComment || quote != 0;
    }

    private static void extractMethod(Path source, int firstLine, int lastLine, String methodName) throws IOException {
        String text = readUtf8(source);
        String newline = text.contains("\r\n") ? "\r\n" : "\n";
        String[] lines = text.split("\\r?\\n", -1);
        if (firstLine < 1 || lastLine < firstLine || lastLine > lines.length) {
            throw new IllegalArgumentException("диапазон строк выходит за пределы файла.");
        }
        int endOffset = -1;
        for (int i = lines.length - 1; i >= 0; i--) {
            if (lines[i].trim().equals("}") || lines[i].trim().startsWith("}")) {
                endOffset = i;
                break;
            }
        }
        if (endOffset < 0) {
            throw new IllegalArgumentException("конечная фигурная скобка класса не найдена.");
        }
        StringBuilder selected = new StringBuilder();
        for (int i = firstLine - 1; i < lastLine; i++) {
            if (selected.length() > 0) {
                selected.append(newline);
            }
            selected.append(lines[i]);
        }
        String callIndent = "";
        for (int i = 0; i < lines[firstLine - 1].length(); i++) {
            char c = lines[firstLine - 1].charAt(i);
            if (c == ' ' || c == '\t') {
                callIndent += c;
            } else {
                break;
            }
        }
        StringBuilder method = new StringBuilder();
        method.append(newline).append(callIndent).append("private void ").append(methodName).append("() {").append(newline);
        for (int i = firstLine - 1; i < lastLine; i++) {
            method.append(lines[i]).append(newline);
        }
        method.append(callIndent).append("}").append(newline);

        StringBuilder result = new StringBuilder();
        for (int i = 0; i < lines.length; i++) {
            if (i == firstLine - 1) {
                result.append(callIndent).append(methodName).append("();").append(newline);
            } else if (i >= firstLine && i < lastLine) {
                continue;
            }
            if (i == endOffset) {
                result.append(method);
            }
            if (i < lines.length) {
                result.append(lines[i]);
                if (i < lines.length - 1) {
                    result.append(newline);
                }
            }
        }
        Files.write(source, result.toString().getBytes(StandardCharsets.UTF_8));
    }

    private static void organizeImports(Path source) throws IOException {
        String text = readUtf8(source);
        String newline = text.contains("\r\n") ? "\r\n" : "\n";
        String[] lines = text.split("\\r?\\n", -1);
        List<String> imports = new ArrayList<>();
        StringBuilder body = new StringBuilder();
        for (String line : lines) {
            String trimmed = line.trim();
            if (trimmed.startsWith("import ") && trimmed.endsWith(";")) {
                imports.add(trimmed);
            } else {
                if (body.length() > 0) {
                    body.append(newline);
                }
                body.append(line);
            }
        }
        imports.sort(String::compareTo);
        List<String> uniqueImports = new ArrayList<>();
        for (String importLine : imports) {
            if (!uniqueImports.contains(importLine)) {
                String importedName = importLine.substring(importLine.indexOf(' ') + 1,
                        importLine.length() - 1).trim();
                String simpleName;
                if (importedName.startsWith("static ")) {
                    simpleName = importedName.substring("static ".length());
                    simpleName = simpleName.substring(simpleName.lastIndexOf('.') + 1);
                } else {
                    simpleName = importedName.substring(importedName.lastIndexOf('.') + 1);
                }
                if (!"*".equals(simpleName) && body.toString().matches("(?s).*\\b"
                        + Pattern.quote(simpleName) + "\\b.*")) {
                    uniqueImports.add(importLine);
                } else if ("*".equals(simpleName)) {
                    uniqueImports.add(importLine);
                }
            }
        }
        int packageEnd = body.indexOf(newline);
        String packageLine = "";
        String rest = body.toString();
        if (rest.startsWith("package ") && packageEnd >= 0) {
            packageLine = rest.substring(0, packageEnd);
            rest = rest.substring(packageEnd + newline.length());
        }
        StringBuilder result = new StringBuilder();
        if (!packageLine.isEmpty()) {
            result.append(packageLine).append(newline).append(newline);
        }
        for (String importLine : uniqueImports) {
            result.append(importLine).append(newline);
        }
        if (!uniqueImports.isEmpty()) {
            result.append(newline);
        }
        result.append(rest);
        Files.write(source, result.toString().getBytes(StandardCharsets.UTF_8));
    }

    private static void printHelp() {
        System.out.println("JForge Compiler Studio " + VERSION);
        System.out.println("Добро пожаловать в компилятор JForge Compiler Studio. Ознакомьтесь как использовать этот компилятор");
        System.out.println("Использование:");
        System.out.println("  java compiler                         интерактивный режим");
        System.out.println("  java compiler cli                     CLI-режим без графического интерфейса");
        System.out.println("  java compiler --cli                   CLI-режим без графического интерфейса");
        System.out.println("  java compiler gui swing               открыть GUI Swing");
        System.out.println("  java compiler support center          открыть службу поддержки");
        System.out.println("  java compiler reference knowledge base  открыть базу знаний JForge Help Center");
        System.out.println("  java compiler ai                      открыть чат Duke AI Assistant");
        System.out.println("  java compiler settings                открыть настройки компилятора");
        System.out.println("  java compiler ai <вопрос>             задать вопрос локальной модели");
        System.out.println("  java compiler ai fix <файл.java>      получить советы по исправлению ошибок");
        System.out.println("  java compiler check <файл.java>       проверить синтаксис и показать диагностику");
        System.out.println("  java compiler analyze <файл.java> [--tree]  проверить и показать ошибки/советы");
        System.out.println("  java compiler tree <файл.java>        показать структурное дерево и диагностику");
        System.out.println("  java compiler compile <файл.java> [--out <каталог>]  скомпилировать");
        System.out.println("  Настройки компилятора: каталог вывода, целевая версия Java, предупреждения.");
        System.out.println("  java compiler fix <файл.java>         применить безопасное форматирование и проверить");
        System.out.println("  java compiler analyzers <файл.java>    технический AST-анализ, метрики и диагностика");
        System.out.println("  java compiler classify <файл.java>     определить типы переменных, методов и типов данных");
        System.out.println("  java compiler refactor rename <файл.java> <старое_имя> <новое_имя>");
        System.out.println("  java compiler refactor extract-variable <файл.java> <имя> <выражение>");
        System.out.println("  java compiler refactor extract-method <файл.java> <первая_строка> <последняя_строка> <имя>");
        System.out.println("  java compiler refactor organize-imports <файл.java>");
        System.out.println("  java compiler refactor format <файл.java>");
        System.out.println("  java compiler results                  показать последние результаты анализаторов");
        System.out.println("  java compiler packages [list]           обнаружить Maven/Gradle и wrapper-файлы");
        System.out.println("  java compiler packages maven <команда>  запустить Maven");
        System.out.println("  java compiler packages gradle <команда> запустить Gradle");
        System.out.println("  java compiler debug <файл.java> [-- аргументы]  проверить, скомпилировать и запустить консольную/Swing-программу");
        System.out.println("  java compiler debug-results             показать последний отчет Debug-запуска");
        System.out.println("  java compiler history                    показать историю сеансов компилятора");
        System.out.println("  java compiler connection database        открыть подключение к своей базе данных");
        System.out.println("  java compiler sql                       открыть SQL-консоль");
        System.out.println("  java compiler sql <запрос>               выполнить SQL-запрос в терминале");
        System.out.println("  java compiler sql --cli                  открыть интерактивную SQL CLI");
        System.out.println("  java JavaCompilerScriptsManager.compiler session <номер>  открыть сеанс и показать введенные команды");
        System.out.println("  connect | disconnect | status | help | history | session <номер> | exit  команды интерактивного режима");
        System.out.println("Требуется JDK. Проверяются исходники и скрипты Java с расширением .java.");
        System.out.println("Еще в компиляторе появился ИИ-помощник Duke AI Assistant, который использует локальную модель Ollama. Она не требует платной подписки и работает абсолютно бесплатно. Вы можете задавать вопросы по Java, компиляции, исправлению ошибок, улучшению кода и другое. Для работы с Duke AI Assistant установите локальную модель Ollama. Для этого выполните команду в терминале: ollama pull qwen2.5-coder:7b.");
        System.out.println("Параметры Duke AI: переменные DUKE_AI_MODEL и DUKE_AI_ENDPOINT.");
        System.out.println("Хотите знать больше о нашем компиляторе? Перейдите по ссылке на наш исходный код GitHub компилятора Java");
        System.out.println("----ССЫЛКА НА НАШ РЕПОЗИТОРИЙ GITHUB----");
        System.out.println("https://github.com/Matvey-ai647/JForge-Compiler-Studio");
        System.out.println("----ССЫЛКА НА ИСХОДНЫЙ КОД КОМПИЛЯТОРА JAVA----");
        System.out.println("https://github.com/Matvey-ai647/JForge-Compiler-Studio/blob/main/compiler.java");
        System.out.println("Посетите наш официальный сайт JForge Compiler Studio");
        System.out.println("----НАШ ОФИЦИАЛЬНЫЙ САЙТ----");
        System.out.println("https://sites.google.com/view/javacompilerscriptsmanager/%D0%B3%D0%BB%D0%B0%D0%B2%D0%BD%D0%B0%D1%8F");
    }

    private static void openDukeAiChat() {
        if (GraphicsEnvironment.isHeadless()) {
            throw new IllegalArgumentException("Чат Duke AI Assistant нельзя открыть в безоконной среде.");
        }
        try {
            SwingUtilities.invokeAndWait(DukeAiChatWindow::showWindow);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IllegalArgumentException("Открытие чата Duke AI Assistant было прервано.", e);
        } catch (InvocationTargetException e) {
            throw new IllegalArgumentException("Не удалось открыть чат Duke AI Assistant: "
                    + e.getCause().getMessage(), e.getCause());
        }
    }

    private static void showReferenceKnowledgeBase() {
        if (GraphicsEnvironment.isHeadless()) {
            throw new IllegalArgumentException(
                    "Справочную базу знаний нельзя открыть в безоконной среде.");
        }
        try {
            SwingUtilities.invokeAndWait(ReferenceKnowledgeBaseWindow::showWindow);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IllegalArgumentException("Открытие справочной базы знаний было прервано.", e);
        } catch (InvocationTargetException e) {
            throw new IllegalArgumentException("Не удалось открыть справочную базу знаний: "
                    + e.getCause().getMessage(), e.getCause());
        }
    }

    private static int runDukeAiQuestion(String[] args) throws IOException {
        String prompt;
        if ("fix".equalsIgnoreCase(args[1])) {
            if (args.length != 3) {
                throw new IllegalArgumentException("использование: ai fix <файл.java>");
            }
            if (!connected) {
                throw new IllegalArgumentException("компилятор отключен. Сначала выполните connect.");
            }
            Path source = validateSource(args[2]);
            StringBuilder diagnostics = new StringBuilder();
            analyze(source, false, null, diagnostics, false);
            String sourceText = new String(Files.readAllBytes(source), StandardCharsets.UTF_8);
            prompt = """
                    Проанализируй Java-файл и помоги исправить обнаруженные проблемы. Сначала перечисли причины ошибок компиляции, затем предложи точечные изменения или исправленный код. Не утверждай, что файл уже изменен.
                    Файл: %s
                    Диагностика компилятора:
                    %s
                    Исходный код:
                    ```java
                    %s
                    ```
                    """.formatted(source, diagnostics, sourceText).stripTrailing();
        } else {
            prompt = String.join(" ", Arrays.copyOfRange(args, 1, args.length));
        }

        List<AssistantMessage> conversation = Arrays.asList(
                new AssistantMessage("system",
                """
                Ты — Duke AI Assistant, помощник по Java, компиляции, исправлению ошибок, улучшению кода, рефакторингу и оптимизации а также по Maven и Gradle и их командам. Давай советы и рекомендации по улучшению кода, исправлению ошибок и оптимизации.
                Отвечай по-русски, кратко и точно. Не утверждай, что изменил файлы.
                """.strip()),
                new AssistantMessage("user", prompt));
        System.out.println("Duke AI Assistant:");
        System.out.println(requestDukeAi(conversation));
        return 0;
    }

    private static String requestDukeAi(List<AssistantMessage> messages) throws IOException {
        String model = System.getenv().getOrDefault("DUKE_AI_MODEL", "qwen2.5-coder:7b");
        String endpoint = System.getenv().getOrDefault(
                "DUKE_AI_ENDPOINT", "http://localhost:11434/api/chat");
        StringBuilder payload = new StringBuilder("{\"model\":")
                .append(jsonString(model))
                .append(",\"stream\":false,\"messages\":[");
        for (int i = 0; i < messages.size(); i++) {
            if (i > 0) {
                payload.append(',');
            }
            AssistantMessage message = messages.get(i);
            payload.append("{\"role\":").append(jsonString(message.role))
                    .append(",\"content\":").append(jsonString(message.content)).append('}');
        }
        payload.append("]}");

        HttpClient client = HttpClient.newBuilder()
                .connectTimeout(Duration.ofSeconds(5))
                .build();
        HttpResponse<String> response;
        try {
            HttpRequest request = HttpRequest.newBuilder(URI.create(endpoint))
                    .timeout(Duration.ofMinutes(5))
                    .header("Content-Type", "application/json")
                    .POST(HttpRequest.BodyPublishers.ofString(payload.toString(), StandardCharsets.UTF_8))
                    .build();
            response = client.send(request, HttpResponse.BodyHandlers.ofString(StandardCharsets.UTF_8));
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IOException("ожидание ответа Ollama было прервано.", e);
        } catch (IllegalArgumentException e) {
            throw new IOException("некорректный адрес DUKE_AI_ENDPOINT: " + endpoint, e);
        }
        String responseBody = response.body();
        if (response.statusCode() < 200 || response.statusCode() >= 300) {
            String detail = jsonStringProperty(responseBody, "error");
            throw new IOException("Ollama вернула HTTP " + response.statusCode()
                    + (detail == null ? "." : ": " + detail));
        }
        String answer = jsonStringProperty(responseBody, "content");
        if (answer == null || answer.isBlank()) {
            String detail = jsonStringProperty(responseBody, "error");
            throw new IOException(detail == null
                    ? "Ollama вернула пустой или непонятный ответ."
                    : detail);
        }
        return answer;
    }

    private static String jsonString(String value) {
        StringBuilder escaped = new StringBuilder("\"");

        for (int i = 0; i < value.length(); i++) {
            char character = value.charAt(i);

            switch (character) {
                case '"' -> escaped.append("\\\"");
                case '\\' -> escaped.append("\\\\");
                case '\b' -> escaped.append("\\b");
                case '\f' -> escaped.append("\\f");
                case '\n' -> escaped.append("\\n");
                case '\r' -> escaped.append("\\r");
                case '\t' -> escaped.append("\\t");
                default -> {
                    if (character < 0x20) {
                        escaped.append(String.format(Locale.ROOT, "\\u%04x", (int) character));
                    } else {
                        escaped.append(character);
                    }
                }
            }
        }

        return escaped.append('"').toString();
    }

    private static String jsonStringProperty(String json, String property) throws IOException {
        String key = "\"" + property + "\"";
        int keyIndex = json.indexOf(key);
        if (keyIndex < 0) {
            return null;
        }
        int cursor = keyIndex + key.length();
        while (cursor < json.length() && Character.isWhitespace(json.charAt(cursor))) {
            cursor++;
        }
        if (cursor >= json.length() || json.charAt(cursor++) != ':') {
            return null;
        }
        while (cursor < json.length() && Character.isWhitespace(json.charAt(cursor))) {
            cursor++;
        }
        if (cursor >= json.length() || json.charAt(cursor++) != '"') {
            return null;
        }

        StringBuilder value = new StringBuilder();
        while (cursor < json.length()) {
            char character = json.charAt(cursor++);
            if (character == '"') {
                return value.toString();
            }
            if (character != '\\') {
                value.append(character);
                continue;
            }
            if (cursor >= json.length()) {
                break;
            }
            char escaped = json.charAt(cursor++);
            switch (escaped) {
                case '"', '\\', '/' -> value.append(escaped);
                case 'b' -> value.append('\b');
                case 'f' -> value.append('\f');
                case 'n' -> value.append('\n');
                case 'r' -> value.append('\r');
                case 't' -> value.append('\t');
                case 'u' -> {
                    if (cursor + 4 > json.length()) {
                        throw new IOException("Ollama вернула некорректную JSON-строку.");
                    }
                    try {
                        value.append((char) Integer.parseInt(
                                json.substring(cursor, cursor + 4), 16));
                    } catch (NumberFormatException e) {
                        throw new IOException(
                                "Ollama вернула некорректную JSON-строку.", e);
                    }
                    cursor += 4;
                }
                default -> {
                    throw new IOException("Ollama вернула некорректную JSON-строку.");
                }
            }
        }
        throw new IOException("Ollama вернула незавершенную JSON-строку.");
    }

    private static final class DukeAiChatWindow {
        private static final String SYSTEM_PROMPT = """
            Ты — Duke AI Assistant, помощник по Java, компиляции и исправлению ошибок. Ещё ты можешь улучшать код, рефакторить и оптимизировать. Давай советы и рекомендации по улучшению кода, исправлению ошибок и оптимизации. Отвечай по-русски, объясняй причины ошибок и предлагай безопасные исправления. Не утверждай, что изменил файлы: только предлагай изменения.
            """.strip();

        private final JFrame frame = new JFrame("Duke AI Assistant");
        private final JPanel conversationPanel = new JPanel(new BorderLayout());
        private final JTextArea transcript = new JTextArea();
        private final JTextField input = new JTextField("Задайте вопрос");
        private final JLabel attachmentsLabel = new JLabel(" ");
        private final JButton attachButton = new JButton("\uD83D\uDCCE");
        private final JButton sendButton = new JButton("\u27A4");
        private final JButton historyButton = new JButton("История чатов");
        private final List<Path> selectedFiles = new ArrayList<>();
        private final List<AssistantMessage> conversation = new ArrayList<>();
        private final Color inputTextColor = input.getForeground();
        private boolean showingPlaceholder = true;
        private boolean transcriptVisible;
        private Long activeChatId;

        private DukeAiChatWindow() {
            conversation.add(new AssistantMessage("system", SYSTEM_PROMPT));
            frame.setDefaultCloseOperation(JFrame.DISPOSE_ON_CLOSE);
            applyGuiAppIcon(frame);
            frame.setMinimumSize(new java.awt.Dimension(560, 440));
            frame.setSize(760, 600);
            frame.setLocationRelativeTo(null);

            conversationPanel.setBorder(BorderFactory.createEmptyBorder(24, 28, 16, 28));
            conversationPanel.add(createWelcomePanel(), BorderLayout.CENTER);
            frame.add(conversationPanel, BorderLayout.CENTER);
            frame.add(createComposer(), BorderLayout.SOUTH);
        }

        private static void showWindow() {
            DukeAiChatWindow window = new DukeAiChatWindow();
            window.frame.setVisible(true);
            window.initializeChatStorage();
        }

        private void initializeChatStorage() {
            if (databaseConnection == null) {
                return;
            }
            SwingWorker<Void, Void> worker = new SwingWorker<Void, Void>() {
                @Override
                protected Void doInBackground() throws Exception {
                    ensureDukeAiChatStorage();
                    return null;
                }

                @Override
                protected void done() {
                    try {
                        get();
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        JOptionPane.showMessageDialog(frame,
                                "Подготовка хранилища чатов была прервана.",
                                "Duke AI Assistant", JOptionPane.ERROR_MESSAGE);
                    } catch (java.util.concurrent.ExecutionException e) {
                        showChatStorageError("Не удалось подготовить хранилище чатов.", e.getCause());
                    }
                }
            };
            worker.execute();
        }

        private JPanel createWelcomePanel() {
            JPanel welcome = new JPanel();
            welcome.setLayout(new BoxLayout(welcome, BoxLayout.Y_AXIS));
            welcome.add(Box.createVerticalGlue());

            JLabel title = new JLabel("Привет! Чем я могу помочь?");
            title.setFont(title.getFont().deriveFont(24.0f));
            title.setAlignmentX(Component.CENTER_ALIGNMENT);
            welcome.add(title);
            welcome.add(Box.createVerticalStrut(12));

            JLabel subtitle = new JLabel("<html><div style='text-align:center; width:560px;'>"
                    + "Duke AI Assistant может допускать ошибки, "
                    + "рекомендуем проверять его ответы</div></html>");
            subtitle.setAlignmentX(Component.CENTER_ALIGNMENT);
            welcome.add(subtitle);
            welcome.add(Box.createVerticalGlue());
            return welcome;
        }

        private JPanel createComposer() {
            JPanel composer = new JPanel(new BorderLayout(8, 8));
            composer.setBorder(BorderFactory.createCompoundBorder(
                    BorderFactory.createMatteBorder(1, 0, 0, 0, new Color(220, 220, 220)),
                    BorderFactory.createEmptyBorder(10, 16, 12, 16)));

            JPanel attachmentRow = new JPanel(new BorderLayout());
            attachmentRow.add(attachmentsLabel, BorderLayout.CENTER);
            composer.add(attachmentRow, BorderLayout.NORTH);

            input.setToolTipText("Задайте вопрос");
            input.setForeground(Color.GRAY);
            input.addActionListener(event -> sendMessage());
            input.addFocusListener(new FocusAdapter() {
                @Override
                public void focusGained(FocusEvent event) {
                    if (showingPlaceholder) {
                        input.setText("");
                        input.setForeground(inputTextColor);
                        showingPlaceholder = false;
                    }
                }

                @Override
                public void focusLost(FocusEvent event) {
                    restorePlaceholder();
                }
            });
            composer.add(input, BorderLayout.CENTER);

            attachButton.setToolTipText("Прикрепить файлы");
            attachButton.getAccessibleContext().setAccessibleName("Прикрепить файлы");
            attachButton.addActionListener(event -> chooseFiles());
            historyButton.addActionListener(event -> showChatHistory());
            sendButton.setToolTipText("Отправить");
            sendButton.getAccessibleContext().setAccessibleName("Отправить");
            sendButton.addActionListener(event -> sendMessage());

            JPanel actions = new JPanel(new BorderLayout());
            actions.add(attachButton, BorderLayout.WEST);
            actions.add(historyButton, BorderLayout.CENTER);
            actions.add(sendButton, BorderLayout.EAST);
            composer.add(actions, BorderLayout.SOUTH);
            return composer;
        }

        private void chooseFiles() {
            JFileChooser chooser = new JFileChooser();
            chooser.setDialogTitle("Выберите файлы для Duke AI Assistant");
            chooser.setMultiSelectionEnabled(true);
            if (chooser.showOpenDialog(frame) == JFileChooser.APPROVE_OPTION) {
                for (java.io.File file : chooser.getSelectedFiles()) {
                    Path path = file.toPath();
                    if (!selectedFiles.contains(path)) {
                        selectedFiles.add(path);
                    }
                }
                updateAttachmentsLabel();
            }
        }

        private void sendMessage() {
            String question = showingPlaceholder ? "" : input.getText().trim();
            if (question.isEmpty() && selectedFiles.isEmpty()) {
                return;
            }

            List<Path> filesForRequest = new ArrayList<>(selectedFiles);
            Long chatIdForRequest = activeChatId;
            StringBuilder visibleMessage = new StringBuilder(question);
            if (!filesForRequest.isEmpty()) {
                if (visibleMessage.length() > 0) {
                    visibleMessage.append('\n');
                }
                visibleMessage.append("Файлы: ");
                for (int i = 0; i < filesForRequest.size(); i++) {
                    if (i > 0) {
                        visibleMessage.append(", ");
                    }
                    visibleMessage.append(filesForRequest.get(i).getFileName());
                }
            }

            showTranscript();
            appendTranscript("Вы: " + visibleMessage + "\n\n");
            input.setText("");
            restorePlaceholder();
            setControlsEnabled(false);

            List<AssistantMessage> priorMessages = new ArrayList<>(conversation);
            SwingWorker<DukeAiReply, Void> worker = new SwingWorker<DukeAiReply, Void>() {
                @Override
                protected DukeAiReply doInBackground() throws Exception {
                    String prompt = buildPrompt(question, filesForRequest);
                    Long persistedChatId = chatIdForRequest;
                    boolean userMessageSaved = false;
                    String persistenceWarning = "";
                    if (databaseConnection == null) {
                        persistenceWarning = "Oracle не подключена; история чата не сохранена.";
                    } else {
                        try {
                            persistedChatId = persistDukeAiUserMessage(
                                    chatIdForRequest, visibleMessage.toString(), prompt);
                            userMessageSaved = true;
                        } catch (SQLException e) {
                            persistenceWarning = sqlErrorMessage(e);
                        }
                    }
                    List<AssistantMessage> requestMessages = new ArrayList<>(priorMessages);
                    requestMessages.add(new AssistantMessage("user", prompt));
                    String response;
                    try {
                        response = requestDukeAi(requestMessages);
                    } catch (IOException e) {
                        String error = e.getMessage() == null ? "неизвестная ошибка." : e.getMessage();
                        return new DukeAiReply(prompt, "", persistedChatId, persistenceWarning, error);
                    }
                    if (userMessageSaved) {
                        try {
                            persistDukeAiAssistantMessage(persistedChatId, response);
                        } catch (SQLException e) {
                            persistenceWarning = appendWarning(persistenceWarning, sqlErrorMessage(e));
                        }
                    }
                    return new DukeAiReply(prompt, response, persistedChatId, persistenceWarning, "");
                }

                @Override
                protected void done() {
                    try {
                        DukeAiReply reply = get();
                        activeChatId = reply.chatId;
                        conversation.add(new AssistantMessage("user", reply.prompt));
                        if (!reply.requestError.isEmpty()) {
                            appendTranscript("Не удалось получить ответ Duke AI Assistant: "
                                    + reply.requestError + "\n\n");
                            if (!reply.persistenceWarning.isEmpty()) {
                                appendTranscript("Не удалось полностью сохранить историю чата: "
                                        + reply.persistenceWarning + "\n\n");
                            }
                            return;
                        }
                        conversation.add(new AssistantMessage("assistant", reply.response));
                        appendTranscript("Duke AI Assistant: " + reply.response + "\n\n");
                        if (!reply.persistenceWarning.isEmpty()) {
                            appendTranscript("Не удалось полностью сохранить историю чата: "
                                    + reply.persistenceWarning + "\n\n");
                        }
                        selectedFiles.clear();
                        updateAttachmentsLabel();
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        appendTranscript("Не удалось получить ответ Duke AI Assistant: ожидание было прервано.\n\n");
                    } catch (java.util.concurrent.ExecutionException e) {
                        Throwable cause = e.getCause();
                        String message = cause == null ? e.getMessage() : cause.getMessage();
                        appendTranscript("Не удалось получить ответ Duke AI Assistant: "
                                + (message == null ? "неизвестная ошибка." : message) + "\n\n");
                    } finally {
                        setControlsEnabled(true);
                        restorePlaceholder();
                        input.requestFocusInWindow();
                    }
                }
            };
            worker.execute();
        }

        private void showChatHistory() {
            if (databaseConnection == null) {
                JOptionPane.showMessageDialog(frame, "Сначала подключите Oracle, чтобы просмотреть историю чатов.",
                        "История чатов", JOptionPane.INFORMATION_MESSAGE);
                return;
            }
            historyButton.setEnabled(false);
            SwingWorker<List<DukeAiChatSummary>, Void> worker =
                    new SwingWorker<List<DukeAiChatSummary>, Void>() {
                @Override
                protected List<DukeAiChatSummary> doInBackground() throws Exception {
                    ensureDukeAiChatStorage();
                    return loadDukeAiChats();
                }

                @Override
                protected void done() {
                    historyButton.setEnabled(true);
                    try {
                        List<DukeAiChatSummary> chats = get();
                        if (chats.isEmpty()) {
                            JOptionPane.showMessageDialog(frame, "Сохранённых диалогов пока нет.",
                                    "История чатов", JOptionPane.INFORMATION_MESSAGE);
                            return;
                        }
                        JList<DukeAiChatSummary> chatList =
                                new JList<>(chats.toArray(new DukeAiChatSummary[0]));
                        chatList.setSelectionMode(javax.swing.ListSelectionModel.SINGLE_SELECTION);
                        chatList.setSelectedIndex(0);
                        JScrollPane scrollPane = new JScrollPane(chatList);
                        scrollPane.setPreferredSize(new java.awt.Dimension(480, 260));
                        int choice = JOptionPane.showConfirmDialog(frame, scrollPane,
                                "Выберите диалог для загрузки", JOptionPane.OK_CANCEL_OPTION,
                                JOptionPane.PLAIN_MESSAGE);
                        if (choice == JOptionPane.OK_OPTION && chatList.getSelectedValue() != null) {
                            loadChat(chatList.getSelectedValue());
                        }
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        JOptionPane.showMessageDialog(frame, "Загрузка истории чатов была прервана.",
                                "История чатов", JOptionPane.ERROR_MESSAGE);
                    } catch (java.util.concurrent.ExecutionException e) {
                        showChatStorageError("Не удалось загрузить историю чатов.", e.getCause());
                    }
                }
            };
            worker.execute();
        }

        private void loadChat(DukeAiChatSummary selectedChat) {
            setControlsEnabled(false);
            SwingWorker<List<AssistantMessage>, Void> worker =
                    new SwingWorker<List<AssistantMessage>, Void>() {
                @Override
                protected List<AssistantMessage> doInBackground() throws Exception {
                    return loadDukeAiChatMessages(selectedChat.chatId);
                }

                @Override
                protected void done() {
                    setControlsEnabled(true);
                    try {
                        List<AssistantMessage> messages = get();
                        activeChatId = selectedChat.chatId;
                        frame.setTitle("Duke AI Assistant — " + selectedChat.title);
                        conversation.clear();
                        conversation.add(new AssistantMessage("system", SYSTEM_PROMPT));
                        conversation.addAll(messages);
                        transcript.setText("");
                        showTranscript();
                        for (AssistantMessage message : messages) {
                            String speaker = "assistant".equals(message.role)
                                    ? "Duke AI Assistant: " : "Вы: ";
                            appendTranscript(speaker + message.content + "\n\n");
                        }
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        JOptionPane.showMessageDialog(frame, "Загрузка диалога была прервана.",
                                "История чатов", JOptionPane.ERROR_MESSAGE);
                    } catch (java.util.concurrent.ExecutionException e) {
                        showChatStorageError("Не удалось загрузить выбранный диалог.", e.getCause());
                    }
                }
            };
            worker.execute();
        }

        private String buildPrompt(String question, List<Path> files) throws IOException {
            StringBuilder prompt = new StringBuilder(question);
            for (Path file : files) {
                String contents = new String(Files.readAllBytes(file), StandardCharsets.UTF_8);
                prompt.append("\n\nПрикрепленный файл: ").append(file)
                        .append("\nСодержимое файла:\n```\n")
                        .append(contents).append("\n```");
            }
            return prompt.toString();
        }

        private void showTranscript() {
            if (transcriptVisible) {
                return;
            }
            transcript.setEditable(false);
            transcript.setLineWrap(true);
            transcript.setWrapStyleWord(true);
            transcript.setBorder(BorderFactory.createEmptyBorder(8, 8, 8, 8));
            JScrollPane scrollPane = new JScrollPane(transcript);
            conversationPanel.removeAll();
            conversationPanel.add(scrollPane, BorderLayout.CENTER);
            conversationPanel.revalidate();
            conversationPanel.repaint();
            transcriptVisible = true;
        }

        private void appendTranscript(String message) {
            transcript.append(message);
            transcript.setCaretPosition(transcript.getDocument().getLength());
        }

        private void setControlsEnabled(boolean enabled) {
            input.setEnabled(enabled);
            attachButton.setEnabled(enabled);
            sendButton.setEnabled(enabled);
            historyButton.setEnabled(enabled);
        }

        private void updateAttachmentsLabel() {
            if (selectedFiles.isEmpty()) {
                attachmentsLabel.setText(" ");
                return;
            }
            StringBuilder names = new StringBuilder("Прикреплено: ");
            for (int i = 0; i < selectedFiles.size(); i++) {
                if (i > 0) {
                    names.append(", ");
                }
                names.append(selectedFiles.get(i).getFileName());
            }
            attachmentsLabel.setText(names.toString());
        }

        private void restorePlaceholder() {
            if (!input.hasFocus() && input.getText().isEmpty()) {
                input.setText("Задайте вопрос");
                input.setForeground(Color.GRAY);
                showingPlaceholder = true;
            } else if (input.hasFocus() && showingPlaceholder) {
                input.setText("");
                input.setForeground(inputTextColor);
                showingPlaceholder = false;
            }
        }
    }

    private static final class DukeAiReply {
        private final String prompt;
        private final String response;
        private final Long chatId;
        private final String persistenceWarning;
        private final String requestError;

        private DukeAiReply(
                String prompt, String response, Long chatId, String persistenceWarning, String requestError) {
            this.prompt = prompt;
            this.response = response;
            this.chatId = chatId;
            this.persistenceWarning = persistenceWarning;
            this.requestError = requestError;
        }
    }

    private static final class AssistantMessage {
        private final String role;
        private final String content;

        private AssistantMessage(String role, String content) {
            this.role = role;
            this.content = content;
        }
    }

    private static final class DukeAiChatSummary {
        private final long chatId;
        private final String title;
        private final Timestamp updatedAt;

        private DukeAiChatSummary(long chatId, String title, Timestamp updatedAt) {
            this.chatId = chatId;
            this.title = title;
            this.updatedAt = updatedAt;
        }

        @Override
        public String toString() {
            return title + " — " + (updatedAt == null ? "" : updatedAt.toString());
        }
    }

    private static synchronized void ensureDukeAiChatStorage() throws SQLException {
        ensureDukeAiChatTable("DUKE_AI_CHATS",
                "CREATE TABLE DUKE_AI_CHATS ("
                        + "CHAT_ID NUMBER PRIMARY KEY, "
                        + "TITLE VARCHAR2(500 CHAR), "
                        + "CREATED_AT TIMESTAMP, "
                        + "UPDATED_AT TIMESTAMP)");
        ensureDukeAiChatTable("DUKE_AI_MESSAGES",
                "CREATE TABLE DUKE_AI_MESSAGES ("
                        + "MESSAGE_ID NUMBER PRIMARY KEY, "
                        + "CHAT_ID NUMBER, "
                        + "ROLE VARCHAR2(50 CHAR), "
                        + "CONTENT CLOB, "
                        + "CREATED_AT TIMESTAMP)");
        ensureDukeAiChatSequence("DUKE_AI_CHAT_SEQ", "DUKE_AI_CHATS", "CHAT_ID");
        ensureDukeAiChatSequence("DUKE_AI_MESSAGE_SEQ", "DUKE_AI_MESSAGES", "MESSAGE_ID");
    }

    private static void ensureDukeAiChatTable(String tableName, String createSql) throws SQLException {
        try (PreparedStatement statement =
                databaseConnection.prepareStatement("SELECT COUNT(*) FROM USER_TABLES WHERE TABLE_NAME = ?")) {
            statement.setString(1, tableName);
            try (ResultSet result = statement.executeQuery()) {
                result.next();
                if (result.getInt(1) > 0) {
                    return;
                }
            }
        }
        try (Statement statement = databaseConnection.createStatement()) {
            statement.executeUpdate(createSql);
        }
    }

    private static void ensureDukeAiChatSequence(String sequenceName, String tableName, String idColumn)
            throws SQLException {
        try (PreparedStatement statement = databaseConnection.prepareStatement(
                "SELECT COUNT(*) FROM USER_SEQUENCES WHERE SEQUENCE_NAME = ?")) {
            statement.setString(1, sequenceName);
            try (ResultSet result = statement.executeQuery()) {
                result.next();
                if (result.getInt(1) > 0) {
                    return;
                }
            }
        }
        long nextValue;
        String nextValueSql = "SELECT NVL(MAX(" + idColumn + "), 0) + 1 FROM " + tableName;
        try (Statement statement = databaseConnection.createStatement();
                ResultSet result = statement.executeQuery(nextValueSql)) {
            result.next();
            nextValue = result.getLong(1);
        }
        try (Statement statement = databaseConnection.createStatement()) {
            statement.executeUpdate(
                    "CREATE SEQUENCE " + sequenceName + " START WITH " + nextValue + " INCREMENT BY 1");
        }
    }

    private static List<DukeAiChatSummary> loadDukeAiChats() throws SQLException {
        List<DukeAiChatSummary> chats = new ArrayList<>();
        String sql = "SELECT CHAT_ID, TITLE, UPDATED_AT FROM DUKE_AI_CHATS ORDER BY UPDATED_AT DESC";
        try (Statement statement = databaseConnection.createStatement();
                ResultSet result = statement.executeQuery(sql)) {
            while (result.next()) {
                chats.add(new DukeAiChatSummary(result.getLong("CHAT_ID"),
                        result.getString("TITLE"), result.getTimestamp("UPDATED_AT")));
            }
        }
        return chats;
    }

    private static List<AssistantMessage> loadDukeAiChatMessages(long chatId) throws SQLException, IOException {
        List<AssistantMessage> messages = new ArrayList<>();
        String sql = "SELECT ROLE, CONTENT FROM DUKE_AI_MESSAGES "
                + "WHERE CHAT_ID = ? ORDER BY CREATED_AT, MESSAGE_ID";
        try (PreparedStatement statement = databaseConnection.prepareStatement(sql)) {
            statement.setLong(1, chatId);
            try (ResultSet result = statement.executeQuery()) {
                while (result.next()) {
                    try (Reader content = result.getCharacterStream("CONTENT")) {
                        messages.add(new AssistantMessage(result.getString("ROLE"), readChatContent(content)));
                    }
                }
            }
        }
        return messages;
    }

    private static String readChatContent(Reader content) throws IOException {
        if (content == null) {
            return "";
        }
        StringBuilder value = new StringBuilder();
        char[] buffer = new char[4096];
        int count;
        while ((count = content.read(buffer)) != -1) {
            value.append(buffer, 0, count);
        }
        return value.toString();
    }

    private static long persistDukeAiUserMessage(Long chatId, String title, String content) throws SQLException {
        ensureDukeAiChatStorage();
        boolean originalAutoCommit = databaseConnection.getAutoCommit();
        try {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(false);
            }
            long persistedChatId = chatId == null ? nextDukeAiSequenceValue("DUKE_AI_CHAT_SEQ") : chatId;
            if (chatId == null) {
                Timestamp now = Timestamp.from(Instant.now());
                try (PreparedStatement statement = databaseConnection.prepareStatement(
                        "INSERT INTO DUKE_AI_CHATS (CHAT_ID, TITLE, CREATED_AT, UPDATED_AT) VALUES (?, ?, ?, ?)")) {
                    statement.setLong(1, persistedChatId);
                    statement.setString(2, truncateChatTitle(title));
                    statement.setTimestamp(3, now);
                    statement.setTimestamp(4, now);
                    statement.executeUpdate();
                }
            }
            insertDukeAiChatMessage(persistedChatId, "user", content);
            updateDukeAiChatTimestamp(persistedChatId);
            databaseConnection.commit();
            return persistedChatId;
        } catch (SQLException e) {
            rollbackDukeAiTransaction(e);
            throw e;
        } finally {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(true);
            }
        }
    }

    private static void persistDukeAiAssistantMessage(long chatId, String content) throws SQLException {
        ensureDukeAiChatStorage();
        boolean originalAutoCommit = databaseConnection.getAutoCommit();
        try {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(false);
            }
            insertDukeAiChatMessage(chatId, "assistant", content);
            updateDukeAiChatTimestamp(chatId);
            databaseConnection.commit();
        } catch (SQLException e) {
            rollbackDukeAiTransaction(e);
            throw e;
        } finally {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(true);
            }
        }
    }

    private static long nextDukeAiSequenceValue(String sequenceName) throws SQLException {
        try (Statement statement = databaseConnection.createStatement();
                ResultSet result = statement.executeQuery("SELECT " + sequenceName + ".NEXTVAL FROM DUAL")) {
            result.next();
            return result.getLong(1);
        }
    }

    private static void insertDukeAiChatMessage(long chatId, String role, String content) throws SQLException {
        String sql = "INSERT INTO DUKE_AI_MESSAGES (MESSAGE_ID, CHAT_ID, ROLE, CONTENT, CREATED_AT) "
                + "VALUES (?, ?, ?, ?, ?)";
        try (PreparedStatement statement = databaseConnection.prepareStatement(sql)) {
            statement.setLong(1, nextDukeAiSequenceValue("DUKE_AI_MESSAGE_SEQ"));
            statement.setLong(2, chatId);
            statement.setString(3, role);
            statement.setCharacterStream(4, new StringReader(content), content.length());
            statement.setTimestamp(5, Timestamp.from(Instant.now()));
            statement.executeUpdate();
        }
    }

    private static void updateDukeAiChatTimestamp(long chatId) throws SQLException {
        try (PreparedStatement statement = databaseConnection.prepareStatement(
                "UPDATE DUKE_AI_CHATS SET UPDATED_AT = ? WHERE CHAT_ID = ?")) {
            statement.setTimestamp(1, Timestamp.from(Instant.now()));
            statement.setLong(2, chatId);
            statement.executeUpdate();
        }
    }

    private static void rollbackDukeAiTransaction(SQLException error) {
        try {
            databaseConnection.rollback();
        } catch (SQLException rollbackError) {
            error.addSuppressed(rollbackError);
        }
    }

    private static String truncateChatTitle(String title) {
        int characterCount = title.codePointCount(0, title.length());
        return characterCount > 500 ? title.substring(0, title.offsetByCodePoints(0, 500)) : title;
    }

    private static String sqlErrorMessage(SQLException error) {
        return error.getMessage() == null ? error.toString() : error.getMessage();
    }

    private static String appendWarning(String current, String addition) {
        return current.isEmpty() ? addition : current + " " + addition;
    }

    private static void showChatStorageError(String message, Throwable cause) {
        String detail = cause == null ? "" : cause.getMessage();
        JOptionPane.showMessageDialog(null,
                message + (detail == null || detail.isEmpty() ? "" : "\n" + detail),
                "Duke AI Assistant", JOptionPane.ERROR_MESSAGE);
    }

    private static List<CompilerSession> loadSessions() throws IOException {
        List<CompilerSession> localSessions = loadLocalSessions();
        if (databaseConnection == null) {
            return localSessions;
        }

        try {
            ensureSessionTable();
            List<Integer> deletedNumbers = loadDeletedSessionNumbers();
            if (!deletedNumbers.isEmpty()) {
                persistSessionsToDatabase(new ArrayList<>(), deletedNumbers);
            }
            List<CompilerSession> databaseSessions = loadDatabaseSessions();
            CompilerSession localActiveSession = findActiveSession(localSessions);
            CompilerSession databaseActiveSession = findActiveSession(databaseSessions);
            if (localActiveSession != null
                    && (databaseActiveSession == null
                    || localActiveSession.number != databaseActiveSession.number)
                    && (databaseActiveSession == null
                    || localActiveSession.usedAt.isAfter(databaseActiveSession.usedAt))) {
                for (CompilerSession session : databaseSessions) {
                    if (session.active) {
                        session.active = false;
                        upsertDatabaseSession(session);
                    }
                }
            }
            boolean synchronizedLocalChanges = false;
            for (CompilerSession localSession : localSessions) {
                CompilerSession databaseSession = findSession(databaseSessions, localSession.number);
                if (databaseSession == null || localSession.usedAt.isAfter(databaseSession.usedAt)) {
                    upsertDatabaseSession(localSession);
                    synchronizedLocalChanges = true;
                }
            }
            if (synchronizedLocalChanges) {
                databaseSessions = loadDatabaseSessions();
            }
            writeLocalSessions(databaseSessions);
            writeDeletedSessionNumbers(new ArrayList<>());
            return databaseSessions;
        } catch (SQLException e) {
            throw new IOException("Не удалось синхронизировать сеансы с Oracle. Локальная копия сохранена.", e);
        }
    }

    private static List<CompilerSession> loadLocalSessions() throws IOException {
        List<CompilerSession> sessions = new ArrayList<>();
        if (!Files.exists(SESSION_HISTORY)) {
            return sessions;
        }
        if (!Files.isRegularFile(SESSION_HISTORY)) {
            throw new IOException("путь истории сеансов не является файлом: " + SESSION_HISTORY);
        }

        List<String> lines = Files.readAllLines(SESSION_HISTORY, StandardCharsets.UTF_8);
        for (int i = 0; i < lines.size(); i++) {
            String[] fields = lines.get(i).split("\t", -1);
            if (fields.length != 4 && fields.length != 5) {
                throw new IOException("повреждена запись истории сеансов в строке " + (i + 1) + ".");
            }
            try {
                int number = Integer.parseInt(fields[0]);
                Instant usedAt = Instant.parse(fields[1]);
                String title = decodeSessionField(fields[2]);
                List<String> commands = new ArrayList<>();
                if (!fields[3].isEmpty()) {
                    for (String encodedCommand : fields[3].split(",", -1)) {
                        commands.add(decodeSessionField(encodedCommand));
                    }
                }
                boolean active = fields.length == 5 && "Y".equals(fields[4]);
                sessions.add(new CompilerSession(number, title, usedAt, commands, active));
            } catch (IllegalArgumentException e) {
                throw new IOException("повреждена запись истории сеансов в строке " + (i + 1) + ".", e);
            }
        }
        List<Integer> deletedNumbers = loadDeletedSessionNumbers();
        sessions.removeIf(session -> deletedNumbers.contains(session.number));
        return sessions;
    }

    private static String saveSession(CompilerSession session) throws IOException {
        List<CompilerSession> sessions;
        try {
            sessions = loadSessions();
        } catch (IOException e) {
            if (databaseConnection == null) {
                throw e;
            }
            sessions = loadLocalSessions();
        }
        CompilerSession existingSession = findSession(sessions, session.number);
        if (session.number == 0) {
            session.number = nextSessionNumber(sessions);
            session.title = "Сеанс компилятора №" + session.number;
            sessions.add(session);
        } else if (existingSession == null) {
            throw new IOException("не удалось найти сохраняемый сеанс №" + session.number + ".");
        } else {
            int index = sessions.indexOf(existingSession);
            sessions.set(index, session);
        }
        session.usedAt = Instant.now();
        session.active = true;
        for (CompilerSession savedSession : sessions) {
            if (savedSession.number != session.number) {
                savedSession.active = false;
            }
        }
        return saveSessionChanges(sessions, new ArrayList<>());
    }

    private static String saveSessionChanges(List<CompilerSession> sessions, List<Integer> deletedSessionNumbers)
            throws IOException {
        int nextNumber = nextSessionNumber(sessions);
        for (CompilerSession session : sessions) {
            if (session.number == 0) {
                session.number = nextNumber++;
                if (session.title == null || session.title.trim().isEmpty()) {
                    session.title = "Сеанс компилятора №" + session.number;
                }
            }
        }
        normalizeActiveSession(sessions);

        List<Integer> allDeletedNumbers = loadDeletedSessionNumbers();
        for (Integer deletedNumber : deletedSessionNumbers) {
            if (!allDeletedNumbers.contains(deletedNumber)) {
                allDeletedNumbers.add(deletedNumber);
            }
        }
        writeDeletedSessionNumbers(allDeletedNumbers);
        writeLocalSessions(sessions);
        if (databaseConnection == null) {
            return "Сеансы сохранены локально; Oracle не подключена. Данные синхронизируются после подключения.";
        }
        try {
            persistSessionsToDatabase(sessions, allDeletedNumbers);
            writeDeletedSessionNumbers(new ArrayList<>());
            return "";
        } catch (SQLException e) {
            return "Локальная копия сохранена. Oracle недоступна; сеансы будут синхронизированы позже: "
                    + e.getMessage();
        }
    }

    private static int nextSessionNumber(List<CompilerSession> sessions) throws IOException {
        int nextNumber = 1;
        for (CompilerSession session : sessions) {
            nextNumber = Math.max(nextNumber, session.number + 1);
        }
        for (Integer deletedNumber : loadDeletedSessionNumbers()) {
            nextNumber = Math.max(nextNumber, deletedNumber + 1);
        }
        return nextNumber;
    }

    private static List<Integer> loadDeletedSessionNumbers() throws IOException {
        List<Integer> deletedNumbers = new ArrayList<>();
        if (!Files.exists(SESSION_DELETIONS)) {
            return deletedNumbers;
        }
        for (String line : Files.readAllLines(SESSION_DELETIONS, StandardCharsets.UTF_8)) {
            if (line.trim().isEmpty()) {
                continue;
            }
            try {
                int sessionNumber = Integer.parseInt(line.trim());
                if (!deletedNumbers.contains(sessionNumber)) {
                    deletedNumbers.add(sessionNumber);
                }
            } catch (NumberFormatException e) {
                throw new IOException("повреждён список удалённых сеансов.", e);
            }
        }
        return deletedNumbers;
    }

    private static void writeDeletedSessionNumbers(List<Integer> deletedNumbers) throws IOException {
        if (deletedNumbers.isEmpty()) {
            Files.deleteIfExists(SESSION_DELETIONS);
            return;
        }
        Path parent = SESSION_DELETIONS.getParent();
        Files.createDirectories(parent);
        List<String> lines = new ArrayList<>();
        for (Integer deletedNumber : deletedNumbers) {
            lines.add(Integer.toString(deletedNumber));
        }
        Path temporaryFile = Files.createTempFile(parent, "compiler-session-deletions-", ".tmp");
        try {
            Files.write(temporaryFile, lines, StandardCharsets.UTF_8);
            try {
                Files.move(temporaryFile, SESSION_DELETIONS, StandardCopyOption.ATOMIC_MOVE,
                        StandardCopyOption.REPLACE_EXISTING);
            } catch (AtomicMoveNotSupportedException e) {
                Files.move(temporaryFile, SESSION_DELETIONS, StandardCopyOption.REPLACE_EXISTING);
            }
        } finally {
            Files.deleteIfExists(temporaryFile);
        }
    }

    private static CompilerSession findActiveSession(List<CompilerSession> sessions) {
        for (CompilerSession session : sessions) {
            if (session.active) {
                return session;
            }
        }
        return null;
    }

    private static SessionLoadResult loadSessionsForDialog() throws IOException {
        try {
            return new SessionLoadResult(loadSessions(), "");
        } catch (IOException e) {
            if (databaseConnection == null) {
                throw e;
            }
            return new SessionLoadResult(loadLocalSessions(),
                    "Oracle недоступна; отображается локальная копия: " + e.getMessage());
        }
    }

    private static void normalizeActiveSession(List<CompilerSession> sessions) {
        boolean activeFound = false;
        for (CompilerSession session : sessions) {
            if (session.active && activeFound) {
                session.active = false;
            } else if (session.active) {
                activeFound = true;
            }
        }
    }

    private static void writeLocalSessions(List<CompilerSession> sessions) throws IOException {

        Path parent = SESSION_HISTORY.getParent();
        Files.createDirectories(parent);
        Path temporaryFile = Files.createTempFile(parent, "compiler-sessions-", ".tmp");
        try {
            List<String> lines = new ArrayList<>();
            for (CompilerSession savedSession : sessions) {
                StringBuilder line = new StringBuilder();
                line.append(savedSession.number).append('\t')
                        .append(savedSession.usedAt).append('\t')
                        .append(encodeSessionField(savedSession.title)).append('\t');
                for (int i = 0; i < savedSession.commands.size(); i++) {
                    if (i > 0) {
                        line.append(',');
                    }
                    line.append(encodeSessionField(savedSession.commands.get(i)));
                }
                line.append('\t').append(savedSession.active ? 'Y' : 'N');
                lines.add(line.toString());
            }
            Files.write(temporaryFile, lines, StandardCharsets.UTF_8);
            try {
                Files.move(temporaryFile, SESSION_HISTORY, StandardCopyOption.ATOMIC_MOVE,
                        StandardCopyOption.REPLACE_EXISTING);
            } catch (AtomicMoveNotSupportedException e) {
                Files.move(temporaryFile, SESSION_HISTORY, StandardCopyOption.REPLACE_EXISTING);
            }
        } finally {
            Files.deleteIfExists(temporaryFile);
        }
    }

    private static void ensureSessionTable() throws SQLException {
        String checkSql = "SELECT COUNT(*) FROM USER_TABLES WHERE TABLE_NAME = ?";
        try (PreparedStatement statement = databaseConnection.prepareStatement(checkSql)) {
            statement.setString(1, "JFORGE_COMPILER_SESSIONS");
            try (ResultSet result = statement.executeQuery()) {
                result.next();
                if (result.getInt(1) > 0) {
                    ensureSessionVectorColumns();
                    return;
                }
            }
        }
        String createSql = "CREATE TABLE JFORGE_COMPILER_SESSIONS ("
                + "SESSION_NUMBER NUMBER(10) PRIMARY KEY, "
                + "TITLE VARCHAR2(500 CHAR) NOT NULL, "
                + "USED_AT TIMESTAMP NOT NULL, "
                + "COMMANDS CLOB NOT NULL, "
                + "IS_ACTIVE CHAR(1) DEFAULT 'N' NOT NULL "
                + "CHECK (IS_ACTIVE IN ('Y', 'N')), "
                + "SEARCH_TEXT CLOB, "
                + "SEARCH_VECTOR VECTOR)";
        try (Statement statement = databaseConnection.createStatement()) {
            statement.executeUpdate(createSql);
        }
    }

    private static void ensureSessionVectorColumns() throws SQLException {
        if (!sessionTableColumnExists("SEARCH_TEXT")) {
            try (Statement statement = databaseConnection.createStatement()) {
                statement.executeUpdate("ALTER TABLE JFORGE_COMPILER_SESSIONS ADD (SEARCH_TEXT CLOB)");
            }
        }
        if (!sessionTableColumnExists("SEARCH_VECTOR")) {
            try (Statement statement = databaseConnection.createStatement()) {
                statement.executeUpdate("ALTER TABLE JFORGE_COMPILER_SESSIONS ADD (SEARCH_VECTOR VECTOR)");
            }
        }
    }

    private static boolean sessionTableColumnExists(String columnName) throws SQLException {
        String sql = "SELECT COUNT(*) FROM USER_TAB_COLUMNS "
                + "WHERE TABLE_NAME = 'JFORGE_COMPILER_SESSIONS' AND COLUMN_NAME = ?";
        try (PreparedStatement statement = databaseConnection.prepareStatement(sql)) {
            statement.setString(1, columnName);
            try (ResultSet result = statement.executeQuery()) {
                result.next();
                return result.getInt(1) > 0;
            }
        }
    }

    private static List<CompilerSession> loadDatabaseSessions() throws SQLException, IOException {
        List<CompilerSession> sessions = new ArrayList<>();
        String sql = "SELECT SESSION_NUMBER, TITLE, USED_AT, COMMANDS, IS_ACTIVE "
                + "FROM JFORGE_COMPILER_SESSIONS ORDER BY SESSION_NUMBER";
        try (Statement statement = databaseConnection.createStatement();
                ResultSet result = statement.executeQuery(sql)) {
            while (result.next()) {
                Timestamp usedAt = result.getTimestamp("USED_AT");
                sessions.add(new CompilerSession(result.getInt("SESSION_NUMBER"),
                        result.getString("TITLE"), usedAt.toInstant(),
                        decodeStoredCommands(result.getString("COMMANDS")),
                        "Y".equals(result.getString("IS_ACTIVE"))));
            }
        }
        return sessions;
    }

    private static List<String> decodeStoredCommands(String storedCommands) throws IOException {
        List<String> commands = new ArrayList<>();
        if (storedCommands == null || storedCommands.isEmpty() || "~".equals(storedCommands)) {
            return commands;
        }
        String[] encodedCommands = storedCommands.split("\\n", -1);
        try {
            for (String encodedCommand : encodedCommands) {
                commands.add(decodeSessionField(encodedCommand));
            }
        } catch (IllegalArgumentException e) {
            throw new IOException("поврежден список команд сеанса в таблице Oracle.", e);
        }
        return commands;
    }

    private static String encodeStoredCommands(List<String> commands) {
        if (commands.isEmpty()) {
            return "~";
        }
        StringBuilder storedCommands = new StringBuilder();
        for (String command : commands) {
            if (storedCommands.length() > 0) {
                storedCommands.append('\n');
            }
            storedCommands.append(encodeSessionField(command));
        }
        return storedCommands.toString();
    }

    private static void indexSessionVectors() throws SQLException, IOException {
        String selectSql = "SELECT SESSION_NUMBER, TITLE, COMMANDS "
                + "FROM JFORGE_COMPILER_SESSIONS "
                + "WHERE SEARCH_VECTOR IS NULL";
        List<Integer> numbers = new ArrayList<>();
        List<String> texts = new ArrayList<>();
        try (Statement statement = databaseConnection.createStatement();
                ResultSet result = statement.executeQuery(selectSql)) {
            while (result.next()) {
                numbers.add(result.getInt("SESSION_NUMBER"));
                String commands = clobToString(result.getClob("COMMANDS"));
                texts.add(result.getString("TITLE") + "\n" + commands.replace("|", "\n"));
            }
        }

        if (numbers.isEmpty()) {
            return;
        }
        String updateSql = "UPDATE JFORGE_COMPILER_SESSIONS "
                + "SET SEARCH_TEXT = ?, SEARCH_VECTOR = TO_VECTOR(?) WHERE SESSION_NUMBER = ?";
        try (PreparedStatement statement = databaseConnection.prepareStatement(updateSql)) {
            for (int i = 0; i < numbers.size(); i++) {
                List<Double> vector = requestOllamaEmbedding(texts.get(i));
                String vectorJson = embeddingJson(vector);
                statement.setCharacterStream(1, new StringReader(texts.get(i)), texts.get(i).length());
                statement.setString(2, vectorJson);
                statement.setInt(3, numbers.get(i));
                statement.executeUpdate();
            }
        }
        if (!databaseConnection.getAutoCommit()) {
            databaseConnection.commit();
        }
    }

    private static List<Double> requestOllamaEmbedding(String text) throws IOException {
        String model = System.getenv().getOrDefault("DUKE_EMBED_MODEL", "nomic-embed-text");
        String chatEndpoint = System.getenv().getOrDefault(
                "DUKE_AI_ENDPOINT", "http://localhost:11434/api/chat");
        URI endpoint;
        try {
            URI chatUri = URI.create(chatEndpoint);
            endpoint = chatUri.resolve("/api/embed");
        } catch (IllegalArgumentException e) {
            throw new IOException("Некорректный адрес DUKE_AI_ENDPOINT: " + chatEndpoint, e);
        }

        String payload = "{\"model\":" + jsonString(model)
                + ",\"input\":" + jsonString(text) + "}";
        HttpClient client = HttpClient.newBuilder()
                .connectTimeout(Duration.ofSeconds(5))
                .build();
        HttpResponse<String> response;
        try {
            HttpRequest request = HttpRequest.newBuilder(endpoint)
                    .timeout(Duration.ofMinutes(2))
                    .header("Content-Type", "application/json")
                    .POST(HttpRequest.BodyPublishers.ofString(payload, StandardCharsets.UTF_8))
                    .build();
            response = client.send(request, HttpResponse.BodyHandlers.ofString(StandardCharsets.UTF_8));
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new IOException("Получение вектора Ollama было прервано.", e);
        } catch (IllegalArgumentException e) {
            throw new IOException("Некорректный адрес Ollama для векторизации: " + endpoint, e);
        }
        if (response.statusCode() < 200 || response.statusCode() >= 300) {
            throw new IOException("Ollama вернула HTTP " + response.statusCode()
                    + " при получении вектора.");
        }
        List<Double> vector = jsonEmbeddingArray(response.body());
        if (vector.isEmpty()) {
            throw new IOException("Ollama не вернула вектор эмбеддинга.");
        }
        return vector;
    }

    private static List<Double> jsonEmbeddingArray(String json) throws IOException {
        String[] keys = {"\"embedding\"", "\"embeddings\""};
        for (String key : keys) {
            int keyIndex = json.indexOf(key);
            if (keyIndex < 0) {
                continue;
            }
            int arrayStart = json.indexOf('[', keyIndex + key.length());
            if (arrayStart < 0) {
                continue;
            }
            if (json.charAt(arrayStart + 1) == '[') {
                arrayStart++;
            }
            int arrayEnd = json.indexOf(']', arrayStart);
            if (arrayEnd < 0) {
                continue;
            }
            String[] parts = json.substring(arrayStart + 1, arrayEnd).split(",");
            List<Double> vector = new ArrayList<>();
            try {
                for (String part : parts) {
                    String number = part.trim();
                    if (!number.isEmpty()) {
                        vector.add(Double.parseDouble(number));
                    }
                }
            } catch (NumberFormatException e) {
                throw new IOException("Ollama вернула некорректные координаты вектора.", e);
            }
            if (!vector.isEmpty()) {
                return vector;
            }
        }
        throw new IOException("Ollama вернула ответ без поля embedding.");
    }

    private static String embeddingJson(List<Double> vector) {
        StringBuilder result = new StringBuilder("[");
        for (int i = 0; i < vector.size(); i++) {
            if (i > 0) {
                result.append(',');
            }
            result.append(vector.get(i));
        }
        return result.append(']').toString();
    }

    private static String clobToString(java.sql.Clob clob) throws SQLException {
        if (clob == null) {
            return "";
        }
        try {
            return clob.getSubString(1, (int) clob.length());
        } finally {
            clob.free();
        }
    }

    private static void upsertDatabaseSession(CompilerSession session) throws SQLException {
        String encodedCommands = encodeStoredCommands(session.commands);
        String updateSql = "UPDATE JFORGE_COMPILER_SESSIONS "
                + "SET TITLE = ?, USED_AT = ?, COMMANDS = ?, IS_ACTIVE = ? WHERE SESSION_NUMBER = ?";
        try (PreparedStatement statement = databaseConnection.prepareStatement(updateSql)) {
            statement.setString(1, session.title);
            statement.setTimestamp(2, Timestamp.from(session.usedAt));
            statement.setCharacterStream(3, new StringReader(encodedCommands), encodedCommands.length());
            statement.setString(4, session.active ? "Y" : "N");
            statement.setInt(5, session.number);
            if (statement.executeUpdate() > 0) {
                return;
            }
        }

        String insertSql = "INSERT INTO JFORGE_COMPILER_SESSIONS "
                + "(SESSION_NUMBER, TITLE, USED_AT, COMMANDS, IS_ACTIVE) VALUES (?, ?, ?, ?, ?)";
        try (PreparedStatement statement = databaseConnection.prepareStatement(insertSql)) {
            statement.setInt(1, session.number);
            statement.setString(2, session.title);
            statement.setTimestamp(3, Timestamp.from(session.usedAt));
            statement.setCharacterStream(4, new StringReader(encodedCommands), encodedCommands.length());
            statement.setString(5, session.active ? "Y" : "N");
            statement.executeUpdate();
        }
    }

    private static void persistSessionsToDatabase(List<CompilerSession> sessions, List<Integer> deletedNumbers)
            throws SQLException {
        ensureSessionTable();
        boolean originalAutoCommit = databaseConnection.getAutoCommit();
        try {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(false);
            }
            for (Integer sessionNumber : deletedNumbers) {
                try (PreparedStatement statement = databaseConnection.prepareStatement(
                        "DELETE FROM JFORGE_COMPILER_SESSIONS WHERE SESSION_NUMBER = ?")) {
                    statement.setInt(1, sessionNumber);
                    statement.executeUpdate();
                }
            }
            for (CompilerSession session : sessions) {
                upsertDatabaseSession(session);
            }
            databaseConnection.commit();
        } catch (SQLException e) {
            try {
                databaseConnection.rollback();
            } catch (SQLException rollbackError) {
                e.addSuppressed(rollbackError);
            }
            throw e;
        } finally {
            if (originalAutoCommit) {
                databaseConnection.setAutoCommit(true);
            }
        }
    }

    private static String encodeSessionField(String value) {
        return Base64.getUrlEncoder().withoutPadding()
                .encodeToString(value.getBytes(StandardCharsets.UTF_8));
    }

    private static String decodeSessionField(String value) {
        return new String(Base64.getUrlDecoder().decode(value), StandardCharsets.UTF_8);
    }

    private static CompilerSession findSession(List<CompilerSession> sessions, int number) {
        for (CompilerSession session : sessions) {
            if (session.number == number) {
                return session;
            }
        }
        return null;
    }

    private static void showSessionHistory() throws IOException {
        List<CompilerSession> sessions = loadSessions();
        if (sessions.isEmpty()) {
            System.out.println("Нет сеансов. Чтобы добавить первый сеанс, начните работать с компилятором. После выхода из компилятора, ваш сеанс использования компилятора сохранится и отобразится в истории сеансов использования компилятора");
            return;
        }
        sessions.sort((left, right) -> Integer.compare(right.number, left.number));
        System.out.printf("%-5s %-30s %-15s %-20s %s%n",
                "№", "Название сеанса", "Номер сеанса", "Дата и время", "Команда");
        for (int i = 0; i < sessions.size(); i++) {
            CompilerSession session = sessions.get(i);
            System.out.printf("%-5d %-30s %-15d %-20s java JavaCompilerScriptsManager.compiler session %d%n",
                    i + 1, session.title, session.number, SESSION_DATE_FORMAT.format(session.usedAt), session.number);
        }
    }

    private static void printSessionCommands(CompilerSession session) {
        System.out.println("Команды сеанса «" + session.title + "» №" + session.number + ":");
        if (session.commands.isEmpty()) {
            System.out.println("В этом сеансе команды еще не вводились. Попробуйте ввести первую команду");
            return;
        }
        for (int i = 0; i < session.commands.size(); i++) {
            System.out.println((i + 1) + ". " + session.commands.get(i));
        }
    }

    private static final class CompilerSession {
        private int number;
        private String title;
        private Instant usedAt;
        private final List<String> commands;
        private boolean active;

        private CompilerSession() {
            this(0, "", Instant.now(), new ArrayList<>(), false);
        }

        private CompilerSession(int number, String title, Instant usedAt, List<String> commands,
                boolean active) {
            this.number = number;
            this.title = title;
            this.usedAt = usedAt;
            this.commands = commands;
            this.active = active;
        }
    }

    private static final class SessionLoadResult {
        private final List<CompilerSession> sessions;
        private final String warning;

        private SessionLoadResult(List<CompilerSession> sessions, String warning) {
            this.sessions = sessions;
            this.warning = warning;
        }
    }

    private static List<CompilerSession> copySessions(List<CompilerSession> sessions) {
        List<CompilerSession> copies = new ArrayList<>();
        for (CompilerSession session : sessions) {
            copies.add(new CompilerSession(session.number, session.title, session.usedAt,
                    new ArrayList<>(session.commands), session.active));
        }
        return copies;
    }

    private static final class GuiSwingWindow {
        private final JFrame frame = new JFrame("JForge Compiler Studio — GUI Swing");
        private final JTextArea console = new JTextArea(20, 80);
        private final JTextField commandField = new JTextField();
        private final JButton runButton = new JButton("Выполнить");
        private final JLabel statusLabel = new JLabel("Готово");
        private final JFileChooser sourceChooser = new JFileChooser(Paths.get(".").toAbsolutePath().normalize().toFile());
        private CompilerSession currentSession = new CompilerSession();
        private Path selectedSourceFile;
        private boolean commandRunning;

        private static void showWindow(Image appIcon) {
            new GuiSwingWindow(appIcon).show();
        }

        private GuiSwingWindow(Image appIcon) {
            if (appIcon != null) {
                frame.setIconImage(appIcon);
            }
            buildWindow();
        }

        private void show() {
            try {
                CompilerSession activeSession = findActiveSession(loadLocalSessions());
                if (activeSession != null) {
                    currentSession = activeSession;
                }
            } catch (IOException e) {
                appendOutput("Ошибка загрузки активного сеанса: " + e.getMessage()
                        + System.lineSeparator());
            }
            frame.setVisible(true);
            commandField.requestFocusInWindow();
            restoreDatabaseConnection();
        }

        private void restoreDatabaseConnection() {
            SwingWorker<DatabaseConnectionDialog.ConnectionAttempt, String> worker =
                    new SwingWorker<DatabaseConnectionDialog.ConnectionAttempt, String>() {
                @Override
                protected DatabaseConnectionDialog.ConnectionAttempt doInBackground() throws Exception {
                    DatabaseConnectionDialog.DatabaseSettings settings =
                            DatabaseConnectionDialog.loadSavedSettings();
                    if (settings == null) {
                        return null;
                    }
                    if (!settings.withoutUser && settings.password.isEmpty()) {
                        publish("Подключение сохранено; для восстановления введите пароль через SQL-консоль");
                        return null;
                    }
                    return DatabaseConnectionDialog.connect(settings);
                }

                @Override
                protected void process(List<String> messages) {
                    if (!messages.isEmpty()) {
                        statusLabel.setText(messages.get(messages.size() - 1));
                    }
                }

                @Override
                protected void done() {
                    try {
                        DatabaseConnectionDialog.ConnectionAttempt attempt = get();
                        if (attempt == null) {
                            return;
                        }
                        databaseConnection = attempt.connection;
                        databaseDriverLoader = attempt.driverLoader;
                        statusLabel.setText("Сохраненное подключение к базе данных восстановлено");
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        statusLabel.setText("Восстановление подключения к базе данных прервано");
                    } catch (java.util.concurrent.ExecutionException e) {
                        Throwable cause = e.getCause();
                        String message = cause.getMessage() == null
                                ? cause.getClass().getSimpleName() : cause.getMessage();
                        statusLabel.setText("Не удалось восстановить подключение: " + message);
                    }
                }
            };
            worker.execute();
        }

        private void buildWindow() {
            frame.setDefaultCloseOperation(JFrame.DO_NOTHING_ON_CLOSE);
            frame.setMinimumSize(new java.awt.Dimension(840, 580));
            frame.setSize(1040, 720);
            frame.setLocationRelativeTo(null);

            JPanel root = new JPanel(new BorderLayout(0, 12));
            root.setBorder(BorderFactory.createEmptyBorder(16, 18, 14, 18));
            root.setBackground(new Color(242, 245, 249));

            JPanel header = new JPanel();
            header.setLayout(new BoxLayout(header, BoxLayout.Y_AXIS));
            header.setBackground(new Color(30, 45, 68));
            header.setBorder(BorderFactory.createEmptyBorder(18, 20, 18, 20));
            JLabel title = new JLabel("Режим GUI Swing");
            title.setForeground(Color.WHITE);
            title.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 25));
            JLabel subtitle = new JLabel("<html><div style='width: 900px;'>Вы перешли в режим GUI Swing. "
                    + "В этом режиме вы можете пользоваться консолью, интеграцию с Maven и Gradle, "
                    + "полными режимами интерактивной консоли и другое.</div></html>");
            subtitle.setForeground(new Color(220, 229, 241));
            subtitle.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
            subtitle.setBorder(BorderFactory.createEmptyBorder(8, 0, 0, 0));
            header.add(title);
            header.add(subtitle);

            JPanel toolbar = new JPanel(new FlowLayout(FlowLayout.LEFT, 8, 8));
            toolbar.setBackground(root.getBackground());
            toolbar.setBorder(BorderFactory.createEmptyBorder(0, 0, 14, 0));
            addToolbarButton(toolbar, "Помощь", () -> setCommand("help"));
            addToolbarButton(toolbar, "Справочная база знаний",
                    () -> setCommand("reference knowledge base"));
            addToolbarButton(toolbar, "Выбрать Java-файл", this::chooseSourceFile);
            addToolbarButton(toolbar, "Проверить", () -> runSelectedFileCommand("check"));
            addToolbarButton(toolbar, "Анализ", () -> runSelectedFileCommand("analyze"));
            addToolbarButton(toolbar, "Компилировать", () -> runSelectedFileCommand("compile"));
            addToolbarButton(toolbar, "Переименовать", this::requestRenameRefactor);
            addToolbarButton(toolbar, "Извлечь переменную", this::requestExtractVariableRefactor);
            addToolbarButton(toolbar, "Извлечь метод", this::requestExtractMethodRefactor);
            addToolbarButton(toolbar, "Организовать импорты", this::runOrganizeImportsRefactor);
            addToolbarButton(toolbar, "Рефакторинг форматирования", this::runFormatRefactor);
            addToolbarButton(toolbar, "Maven", () -> requestBuildToolCommand("maven"));
            addToolbarButton(toolbar, "Gradle", () -> requestBuildToolCommand("gradle"));
            addToolbarButton(toolbar, "Менеджеры пакетов", () -> setCommand("packages list"));
            addToolbarButton(toolbar, "Настройки", () -> setCommand("settings"));
            addToolbarButton(toolbar, "SQL-консоль", this::openSqlConsole);
            addToolbarButton(toolbar, "Duke AI Assistant", this::openDukeAiChat);
            addToolbarButton(toolbar, "Сеансы использования", this::showSessionManager);
            addToolbarButton(toolbar, "Служба поддержки", this::openSupportCenter);
            addToolbarButton(toolbar, "Очистить", () -> console.setText(""));
            addToolbarButton(toolbar, "Выйти из GUI Swing", this::requestExit);

            JScrollPane toolbarScroll = new JScrollPane(toolbar,
                    JScrollPane.VERTICAL_SCROLLBAR_NEVER,
                    JScrollPane.HORIZONTAL_SCROLLBAR_AS_NEEDED);
            toolbarScroll.setBorder(BorderFactory.createEmptyBorder());
            toolbarScroll.getHorizontalScrollBar().setUnitIncrement(24);

            console.setEditable(false);
            console.setLineWrap(false);
            console.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 13));
            console.setBackground(new Color(19, 27, 39));
            console.setForeground(new Color(224, 233, 244));
            console.setCaretColor(Color.WHITE);
            console.setBorder(BorderFactory.createEmptyBorder(12, 12, 12, 12));
            JScrollPane consoleScroll = new JScrollPane(console);
            consoleScroll.setBorder(BorderFactory.createLineBorder(new Color(195, 205, 218)));

            JPanel consolePanel = new JPanel(new BorderLayout(0, 4));
            consolePanel.setOpaque(false);
            consolePanel.add(toolbarScroll, BorderLayout.NORTH);
            consolePanel.add(consoleScroll, BorderLayout.CENTER);

            JLabel prompt = new JLabel("java>");
            prompt.setFont(new Font(Font.MONOSPACED, Font.BOLD, 14));
            JPanel inputPanel = new JPanel(new BorderLayout(8, 0));
            inputPanel.setBackground(root.getBackground());
            inputPanel.add(prompt, BorderLayout.WEST);
            inputPanel.add(commandField, BorderLayout.CENTER);
            inputPanel.add(runButton, BorderLayout.EAST);
            JPanel footer = new JPanel(new BorderLayout());
            footer.setBackground(root.getBackground());
            footer.add(inputPanel, BorderLayout.CENTER);
            footer.add(statusLabel, BorderLayout.SOUTH);
            statusLabel.setBorder(BorderFactory.createEmptyBorder(7, 0, 0, 0));

            root.add(header, BorderLayout.NORTH);
            root.add(consolePanel, BorderLayout.CENTER);
            root.add(footer, BorderLayout.SOUTH);
            frame.setContentPane(root);

            sourceChooser.setDialogTitle("Выберите исходный Java-файл");
            sourceChooser.setFileFilter(new FileNameExtensionFilter("Исходные файлы Java (*.java)", "java"));
            runButton.addActionListener(event -> submitCommand());
            commandField.addActionListener(event -> submitCommand());
            bindShortcut(KeyEvent.VK_O, InputEvent.CTRL_DOWN_MASK,
                    "choose-source-file", this::chooseSourceFile);
            bindShortcut(KeyEvent.VK_ENTER, InputEvent.CTRL_DOWN_MASK,
                    "submit-command", this::submitCommand);
            bindShortcut(KeyEvent.VK_F1, 0,
                    "open-help", () -> setCommand("reference knowledge base"));
            bindShortcut(KeyEvent.VK_K, InputEvent.CTRL_DOWN_MASK | InputEvent.SHIFT_DOWN_MASK,
                    "check-source-file", () -> runSelectedFileCommand("check"));
            bindShortcut(KeyEvent.VK_A, InputEvent.CTRL_DOWN_MASK | InputEvent.SHIFT_DOWN_MASK,
                    "analyze-source-file", () -> runSelectedFileCommand("analyze"));
            bindShortcut(KeyEvent.VK_B, InputEvent.CTRL_DOWN_MASK | InputEvent.SHIFT_DOWN_MASK,
                    "compile-source-file", () -> runSelectedFileCommand("compile"));
            bindShortcut(KeyEvent.VK_L, InputEvent.CTRL_DOWN_MASK,
                    "clear-console", () -> console.setText(""));
            bindShortcut(KeyEvent.VK_COMMA, InputEvent.CTRL_DOWN_MASK,
                    "open-settings", () -> setCommand("settings"));
            bindShortcut(KeyEvent.VK_S, InputEvent.CTRL_DOWN_MASK | InputEvent.SHIFT_DOWN_MASK,
                    "open-sessions", this::showSessionManager);
            frame.addWindowListener(new WindowAdapter() {
                @Override
                public void windowClosing(WindowEvent event) {
                    requestExit();
                }
            });

            appendOutput("JForge Compiler Studio " + VERSION + System.lineSeparator()
                    + "Здравствуйте! Консоль готова. Введите help для списка команд. Команды Maven и Gradle доступны "
                    + "через packages maven <команда> и packages gradle <команда>."
                    + System.lineSeparator());
        }

        private void bindShortcut(int keyCode, int modifiers, String actionName, Runnable action) {
            JComponent rootPane = frame.getRootPane();
            rootPane.getInputMap(JComponent.WHEN_IN_FOCUSED_WINDOW)
                    .put(KeyStroke.getKeyStroke(keyCode, modifiers), actionName);
            rootPane.getActionMap().put(actionName, new AbstractAction() {
                @Override
                public void actionPerformed(java.awt.event.ActionEvent event) {
                    action.run();
                }
            });
        }

        private void addToolbarButton(JPanel toolbar, String label, Runnable action) {
            JButton button = new JButton(label);
            button.addActionListener(event -> action.run());
            toolbar.add(button);
        }

        private void openSupportCenter() {
            SupportCenterDialog.showDialog(frame);
        }

        private void ensureSelectedSourceFile() {
            if (selectedSourceFile == null) {
                chooseSourceFile();
            }
        }

        private void requestRenameRefactor() {
            ensureSelectedSourceFile();
            if (selectedSourceFile == null) {
                return;
            }
            String oldName = JOptionPane.showInputDialog(frame, "Имя для переименования:");
            if (oldName == null || oldName.trim().isEmpty()) {
                return;
            }
            String newName = JOptionPane.showInputDialog(frame,
                    "Новое имя для '" + oldName.trim() + "':");
            if (newName == null || newName.trim().isEmpty()) {
                return;
            }
            setCommand("refactor rename \"" + selectedSourceFile + "\" "
                    + oldName.trim() + " " + newName.trim());
        }

        private void requestExtractVariableRefactor() {
            ensureSelectedSourceFile();
            if (selectedSourceFile == null) {
                return;
            }
            String name = JOptionPane.showInputDialog(frame, "Имя новой переменной:");
            if (name == null || name.trim().isEmpty()) {
                return;
            }
            String expression = JOptionPane.showInputDialog(frame,
                    "Выражение для извлечения:");
            if (expression == null || expression.trim().isEmpty()) {
                return;
            }
            setCommand("refactor extract-variable \"" + selectedSourceFile + "\" "
                    + name.trim() + " " + expression.trim());
        }

        private void requestExtractMethodRefactor() {
            ensureSelectedSourceFile();
            if (selectedSourceFile == null) {
                return;
            }
            String firstLine = JOptionPane.showInputDialog(frame, "Первая строка фрагмента:");
            String lastLine = firstLine == null
                    ? null : JOptionPane.showInputDialog(frame, "Последняя строка фрагмента:");
            String name = lastLine == null
                    ? null : JOptionPane.showInputDialog(frame, "Имя нового метода:");
            if (firstLine == null || lastLine == null || name == null
                    || firstLine.trim().isEmpty() || lastLine.trim().isEmpty()
                    || name.trim().isEmpty()) {
                return;
            }
            setCommand("refactor extract-method \"" + selectedSourceFile + "\" "
                    + firstLine.trim() + " " + lastLine.trim() + " " + name.trim());
        }

        private void runOrganizeImportsRefactor() {
            ensureSelectedSourceFile();
            if (selectedSourceFile != null) {
                setCommand("refactor organize-imports \"" + selectedSourceFile + "\"");
            }
        }

        private void runFormatRefactor() {
            ensureSelectedSourceFile();
            if (selectedSourceFile != null) {
                setCommand("refactor format \"" + selectedSourceFile + "\"");
            }
        }

        private void openSqlConsole() {
            if (databaseConnection == null) {
                statusLabel.setText("База данных не подключена");
                DatabaseConnectionDialog.showDialog();
            }
            if (databaseConnection != null) {
                statusLabel.setText("База данных подключена");
                SwingUtilities.invokeLater(SqlConsoleWindow::showWindow);
            }
        }

        private void openDukeAiChat() {
            if (GraphicsEnvironment.isHeadless()) {
                statusLabel.setText("Чат Duke AI Assistant недоступен в безоконной среде");
                return;
            }
            SwingUtilities.invokeLater(DukeAiChatWindow::showWindow);
        }

        private void setCommand(String command) {
            commandField.setText(command);
            submitCommand();
        }

        private void chooseSourceFile() {
            if (sourceChooser.showOpenDialog(frame) == JFileChooser.APPROVE_OPTION) {
                selectedSourceFile = sourceChooser.getSelectedFile().toPath().toAbsolutePath().normalize();
                statusLabel.setText("Выбран файл: " + selectedSourceFile);
            }
        }

        private void runSelectedFileCommand(String command) {
            if (selectedSourceFile == null) {
                chooseSourceFile();
            }
            if (selectedSourceFile != null) {
                commandField.setText(command + " \"" + selectedSourceFile + "\"");
                submitCommand();
            }
        }

        private void requestBuildToolCommand(String tool) {
            String buildCommand = JOptionPane.showInputDialog(frame,
                    "Введите команду " + tool + " (например, test или build):",
                    "Запуск " + tool, JOptionPane.QUESTION_MESSAGE);
            if (buildCommand != null && !buildCommand.trim().isEmpty()) {
                commandField.setText("packages " + tool + " " + buildCommand.trim());
                submitCommand();
            }
        }

        private void showSessionManager() {
            if (commandRunning) {
                JOptionPane.showMessageDialog(frame, "Дождитесь завершения текущей команды.",
                        "Команда выполняется", JOptionPane.INFORMATION_MESSAGE);
                return;
            }
            commandRunning = true;
            runButton.setEnabled(false);
            commandField.setEnabled(false);
            statusLabel.setText("Сохраняется текущий сеанс...");
            SwingWorker<String, Void> worker = new SwingWorker<String, Void>() {
                @Override
                protected String doInBackground() throws IOException {
                    if (currentSession.number == 0 && currentSession.commands.isEmpty()) {
                        return "";
                    }
                    return saveSession(currentSession);
                }

                @Override
                protected void done() {
                    try {
                        String warning = get();
                        if (!warning.isEmpty()) {
                            JOptionPane.showMessageDialog(frame, warning,
                                    "Локальное сохранение", JOptionPane.WARNING_MESSAGE);
                        }
                        new SessionManagerDialog(frame, selectedSession -> {
                            currentSession = selectedSession == null
                                    ? new CompilerSession() : selectedSession;
                            if (selectedSession != null) {
                                appendOutput("Используется сеанс «" + selectedSession.title + "» №"
                                        + selectedSession.number + System.lineSeparator());
                            }
                        }).showDialog();
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        JOptionPane.showMessageDialog(frame, "Сохранение сеанса прервано.",
                                "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
                    } catch (ExecutionException e) {
                        Throwable cause = e.getCause();
                        JOptionPane.showMessageDialog(frame,
                                cause == null ? e.getMessage() : cause.getMessage(),
                                "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
                    } finally {
                        commandRunning = false;
                        runButton.setEnabled(true);
                        commandField.setEnabled(true);
                        commandField.requestFocusInWindow();
                        statusLabel.setText("Готово");
                    }
                }
            };
            worker.execute();
        }

        private void submitCommand() {
            if (commandRunning) {
                return;
            }
            String commandLine = commandField.getText().trim();
            if (commandLine.isEmpty()) {
                return;
            }
            commandField.setText("");
            currentSession.commands.add(commandLine);

            String[] commandArgs;
            try {
                commandArgs = splitCommand(commandLine);
            } catch (IllegalArgumentException e) {
                appendOutput("java> " + commandLine + System.lineSeparator()
                        + "Ошибка: " + e.getMessage() + System.lineSeparator());
                return;
            }
            if (commandArgs.length == 0) {
                return;
            }
            appendOutput("java> " + commandLine + System.lineSeparator());
            if ("exit".equalsIgnoreCase(commandArgs[0]) || "quit".equalsIgnoreCase(commandArgs[0])) {
                requestExit();
                return;
            }

            commandRunning = true;
            runButton.setEnabled(false);
            commandField.setEnabled(false);
            statusLabel.setText("Выполняется команда...");
            SwingWorker<String, Void> worker = new SwingWorker<String, Void>() {
                @Override
                protected String doInBackground() {
                    return executeCommand(commandArgs);
                }

                @Override
                protected void done() {
                    try {
                        appendOutput(get());
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        appendOutput("Выполнение команды прервано." + System.lineSeparator());
                    } catch (ExecutionException e) {
                        Throwable cause = e.getCause();
                        appendOutput("Ошибка выполнения команды: "
                                + (cause == null ? e.getMessage() : cause.getMessage())
                                + System.lineSeparator());
                    } finally {
                        commandRunning = false;
                        runButton.setEnabled(true);
                        commandField.setEnabled(true);
                        commandField.requestFocusInWindow();
                        statusLabel.setText("Готово");
                    }
                }
            };
            worker.execute();
        }

        private String executeCommand(String[] commandArgs) {
            ByteArrayOutputStream output = new ByteArrayOutputStream();
            synchronized (COMMAND_OUTPUT_LOCK) {
                PrintStream originalOut = System.out;
                PrintStream originalErr = System.err;
                PrintStream captured = new PrintStream(output, true, StandardCharsets.UTF_8);
                try {
                    System.setOut(captured);
                    System.setErr(captured);
                    if ("session".equalsIgnoreCase(commandArgs[0])) {
                        selectSession(commandArgs);
                    } else {
                        int exitCode = runCommand(commandArgs);
                        if (exitCode != 0) {
                            System.err.println("Команда завершилась с кодом " + exitCode + ".");
                        }
                    }
                } catch (IOException | IllegalArgumentException e) {
                    System.err.println("Ошибка: " + e.getMessage());
                } finally {
                    captured.flush();
                    System.setOut(originalOut);
                    System.setErr(originalErr);
                    captured.close();
                }
            }
            return new String(output.toByteArray(), StandardCharsets.UTF_8);
        }

        private void selectSession(String[] commandArgs) throws IOException {
            if (commandArgs.length != 2) {
                throw new IllegalArgumentException("использование: session <номер>");
            }
            int sessionNumber;
            try {
                sessionNumber = Integer.parseInt(commandArgs[1]);
            } catch (NumberFormatException e) {
                throw new IllegalArgumentException("номер сеанса должен быть целым числом.");
            }
            CompilerSession selectedSession = findSession(loadSessions(), sessionNumber);
            if (selectedSession == null) {
                throw new IllegalArgumentException("сеанс №" + sessionNumber + " не найден.");
            }
            if (currentSession.number != selectedSession.number) {
                String warning = saveSession(currentSession);
                if (!warning.isEmpty()) {
                    System.out.println(warning);
                }
                selectedSession.active = true;
                warning = saveSession(selectedSession);
                if (!warning.isEmpty()) {
                    System.out.println(warning);
                }
                currentSession = selectedSession;
            }
            printSessionCommands(currentSession);
        }

        private void requestExit() {
            if (commandRunning) {
                JOptionPane.showMessageDialog(frame, "Дождитесь завершения текущей команды.",
                        "Команда выполняется", JOptionPane.INFORMATION_MESSAGE);
                return;
            }

            try {
                CompilerSettings settings = loadCompilerSettings();
                if (!settings.dontShowGuiExitConfirmation) {
                    JCheckBox dontShowAgain = new JCheckBox("Больше не показывать");
                    Object[] message = {"Выйти из режима GUI Swing?", dontShowAgain};
                    Object[] options = {"Да", "Нет"};
                    int answer = JOptionPane.showOptionDialog(frame, message,
                            "Выход из GUI Swing", JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE,
                            null, options, options[1]);
                    if (answer != 0) {
                        return;
                    }
                    if (dontShowAgain.isSelected()) {
                        settings.dontShowGuiExitConfirmation = true;
                        saveCompilerSettings(settings);
                    }
                }
            } catch (IOException | IllegalArgumentException e) {
                JOptionPane.showMessageDialog(frame,
                        "Не удалось загрузить или сохранить настройку выхода: " + e.getMessage(),
                        "Ошибка настройки", JOptionPane.ERROR_MESSAGE);
                return;
            }

            try {
                String warning = saveSession(currentSession);
                if (!warning.isEmpty()) {
                    JOptionPane.showMessageDialog(frame, warning,
                            "Локальное сохранение", JOptionPane.WARNING_MESSAGE);
                }
                frame.dispose();
            } catch (IOException e) {
                JOptionPane.showMessageDialog(frame, "Не удалось сохранить сеанс: " + e.getMessage(),
                        "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
            }
        }

        private void appendOutput(String text) {
            if (text == null || text.isEmpty()) {
                return;
            }
            console.append(text);
            console.setCaretPosition(console.getDocument().getLength());
        }
    }

    private static final class ReferenceKnowledgeBaseWindow {
        private static final String[][] SECTIONS = {
            {"Начало работы", """
                JForge Help Center — справочный центр JForge Compiler Studio.

                Для запуска из папки проекта используйте:
                  java compiler.java

                Чтобы открыть графический интерфейс:
                  java compiler gui swing

                В интерактивной консоли введите help, чтобы увидеть список доступных команд.
                Для завершения интерактивного режима используйте exit.
                """},
            {"Команды и режимы", """
                Основные способы работы:
                  java compiler cli
                Запускает консоль без графического интерфейса.

                  java compiler check <файл.java>
                Проверяет исходный файл и выводит диагностику.

                  java compiler analyze <файл.java> [--tree]
                Выполняет анализ, а с --tree также показывает дерево исходного кода.

                  java compiler compile <файл.java> [--out <каталог>]
                Проверяет и компилирует файл в каталог, заданный настройкой или --out.

                Пути с пробелами заключайте в кавычки.
                """},
            {"Проверка и диагностика", """
                check подходит для быстрой проверки синтаксиса. analyze показывает более подробный
                отчет, включая ошибки и рекомендации; tree дополнительно выводит структуру программы.

                Диагностика компилятора содержит тип сообщения и, если доступно, позицию в исходнике.
                Сначала исправляйте сообщения ERROR, затем повторите проверку. Предупреждения могут
                указывать на потенциальные проблемы, даже если исходник компилируется.
                """},
            {"Компиляция", """
                Запустите:
                  java compiler compile "путь к файлу.java"

                Каталог вывода можно задать параметром:
                  java compiler compile Main.java --out build\\classes

                Для выполнения компиляции требуется JDK. Результат проверки и сведения о созданных
                классах выводятся в консоль. Параметры целевой версии и каталога вывода находятся
                в настройках компилятора.
                """},
            {"Исправление и форматирование", """
                Команда:
                  java compiler fix <файл.java>

                выполняет безопасное форматирование: удаляет пробелы в конце строк и добавляет
                завершающий перевод строки, после чего запускает проверку файла.

                Перед изменениями сохраните важные данные или используйте систему контроля версий.
                """},
            {"Рефакторинг", """
                Доступные операции вызываются через refactor:
                  java compiler refactor rename <файл.java> <старое_имя> <новое_имя>
                  java compiler refactor extract-variable <файл.java> <имя> <выражение>
                  java compiler refactor extract-method <файл.java> <первая_строка> <последняя_строка> <имя>
                  java compiler refactor organize-imports <файл.java>
                  java compiler refactor format <файл.java>

                В GUI выберите файл, затем используйте соответствующую кнопку. Проверьте результат
                и повторно выполните check или analyze.
                """},
            {"AST-анализ и классификация", """
                java compiler analyzers <файл.java>
                Запускает технический AST-анализ, метрики и диагностику.

                java compiler classify <файл.java>
                Показывает классификацию переменных, методов и типов данных.

                java compiler tree <файл.java>
                Выводит структурное дерево программы.

                Результаты последнего анализа можно просмотреть командой:
                  java compiler results
                """},
            {"Maven и Gradle", """
                Сначала обнаружьте build-файлы:
                  java compiler packages list

                Затем выполните команду сборщика:
                  java compiler packages maven test
                  java compiler packages gradle build

                В GUI используйте кнопки Maven или Gradle и введите команду сборки. Для проекта
                обычно предпочтительны Maven/Gradle wrapper-файлы, если они настроены.
                """},
            {"Запуск и отладка", """
                Команда debug проверяет, компилирует и запускает Java-программу:
                  java compiler debug <файл.java>

                Аргументы программы указываются после разделителя --:
                  java compiler debug Main.java -- first second

                Последний отчет можно посмотреть командой java compiler debug-results.
                Запускайте только исходники, которым доверяете.
                """},
            {"Настройки и сеансы", """
                Откройте настройки:
                  java compiler settings

                Там доступны параметры компиляции, включая каталог вывода и целевую версию Java.

                Команда history показывает сохраненные сеансы, а session <номер> открывает выбранный.
                В GUI кнопка «Сеансы использования» позволяет просматривать и переключать сеансы.
                """},
            {"Подключение базы данных и SQL", """
                Подключение настраивается командой:
                  java compiler connection database

                После успешного подключения команда java compiler sql открывает SQL-консоль.
                Для терминального режима используйте java compiler sql --cli.

                Интерактивный SQL выполняет запросы к выбранному подключению. Проверяйте запрос
                и выбранную базу перед выполнением операций, изменяющих данные.
                """},
            {"Горячие клавиши", """
                В основном окне GUI Swing доступны сочетания:
                  Ctrl+O — выбрать Java-файл;
                  Ctrl+Enter — выполнить введенную команду;
                  F1 — открыть эту базу знаний;
                  Ctrl+Shift+K — проверить выбранный файл;
                  Ctrl+Shift+A — проанализировать выбранный файл;
                  Ctrl+Shift+B — скомпилировать выбранный файл;
                  Ctrl+L — очистить вывод консоли;
                  Ctrl+, — открыть настройки;
                  Ctrl+Shift+S — открыть менеджер сеансов.

                Если файл еще не выбран, команды проверки, анализа и компиляции сначала предложат
                выбрать Java-файл. В SQL-консоли нажмите F5 или Ctrl+Enter, чтобы выполнить запрос.
                """},
            {"Duke AI Assistant", """
                Duke AI Assistant можно открыть командой:
                  java compiler ai

                Он работает с локальной моделью Ollama. Для начала настройте Ollama и установите
                совместимую модель, например qwen2.5-coder:7b. Адрес сервера и имя модели
                настраиваются переменными DUKE_AI_ENDPOINT и DUKE_AI_MODEL.

                Ответы ИИ могут содержать ошибки — проверяйте рекомендации и тестируйте изменения.
                """},
            {"Типичные проблемы", """
                «GUI Swing недоступен» — приложение запущено в безоконной среде. Используйте CLI
                или запустите программу в окружении с графическим интерфейсом.

                «Не найден компилятор Java» — проверьте установку JDK и переменную PATH.

                Ошибка пути к файлу — проверьте текущую папку, расширение .java и кавычки вокруг
                путей, содержащих пробелы.

                Ошибка Maven/Gradle — проверьте build-файл, wrapper и доступность нужных зависимостей.
                Для подробностей выполните команду заново и прочитайте полный вывод.

                "Не удалось восстановить подключение: ORA-12541: Невозможно подключиться к базе данных" — озночает что база данных недоступна или параметры подключения неверны. Проверьте хост, порт, SID/Service Name и учетные данные.
                Если база данных работает на локальной машине, убедитесь, что слушатель (listener) запущен и порт открыт. Рекомендуется использовать специальный контейнер Docker, для изоляции базы данных Oracle.
                """},
            {"История разработки", """
                JForge Compiler Studio написан на Java с Dockerfile для того чтобы JDK был изолированным, не сбивал задачи и правильно работал.
                Разработка компилятора JForge началась 13 ноября 2026 года. Первый выпуск был версией 1.0.0 с JDK 8. Сейчас выпуск последней версии с JDK 27.

                Потребуется JDK 27. Убедитесь что JDK установлен и доступен в переменной PATH. Для проверки выполните java -version.

                
                """},
            {"Ресурсы", """
                Ресурсы находятся в репозитории GitHub проекта JForge Compiler Studio.

                Ссылка на репозиторий GitHub находятся в разделе "Быстрые ссылки"
                
                
            """},
            {"Быстрые ссылки", """
                Полный список команд:
                  java compiler help

                Открыть базу знаний JForge Help Center:
                  java compiler reference knowledge base

                Репозиторий проекта на GitHub:
                https://github.com/Matvey-ai647/JForge-Compiler-Studio
                """}
        };

        private final JFrame frame = new JFrame("JForge Help Center");
        private final JTextField searchField = new JTextField();
        private final JList<String> sectionList = new JList<>();
        private final JLabel sectionTitle = new JLabel("Выберите раздел");
        private final JTextArea sectionContent = new JTextArea();

        private static void showWindow() {
            new ReferenceKnowledgeBaseWindow().frame.setVisible(true);
        }

        private ReferenceKnowledgeBaseWindow() {
            frame.setDefaultCloseOperation(JFrame.DISPOSE_ON_CLOSE);
            applyGuiAppIcon(frame);
            frame.setMinimumSize(new java.awt.Dimension(760, 520));
            frame.setSize(980, 680);
            frame.setLocationRelativeTo(null);

            JPanel root = new JPanel(new BorderLayout(12, 12));
            root.setBorder(BorderFactory.createEmptyBorder(18, 18, 18, 18));
            root.setBackground(new Color(242, 245, 249));

            JPanel header = new JPanel();
            header.setLayout(new BoxLayout(header, BoxLayout.Y_AXIS));
            header.setBackground(new Color(30, 45, 68));
            header.setBorder(BorderFactory.createEmptyBorder(16, 20, 16, 20));
            JLabel title = new JLabel("Добро пожаловать в JForge Help Center");
            title.setForeground(Color.WHITE);
            title.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 25));
            JLabel subtitle = new JLabel("Справочная база знаний JForge Compiler Studio");
            subtitle.setForeground(new Color(220, 229, 241));
            subtitle.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
            subtitle.setBorder(BorderFactory.createEmptyBorder(7, 0, 0, 0));
            header.add(title);
            header.add(subtitle);

            JPanel navigation = new JPanel(new BorderLayout(0, 8));
            navigation.setBackground(Color.WHITE);
            navigation.setBorder(BorderFactory.createCompoundBorder(
                    BorderFactory.createLineBorder(new Color(210, 218, 228)),
                    BorderFactory.createEmptyBorder(10, 10, 10, 10)));
            searchField.setToolTipText("Поиск по названию и содержимому разделов");
            searchField.addActionListener(event -> filterSections());
            JButton searchButton = new JButton("Найти");
            searchButton.addActionListener(event -> filterSections());
            JPanel searchPanel = new JPanel(new BorderLayout(6, 0));
            searchPanel.add(searchField, BorderLayout.CENTER);
            searchPanel.add(searchButton, BorderLayout.EAST);
            sectionList.setSelectionMode(javax.swing.ListSelectionModel.SINGLE_SELECTION);
            sectionList.addListSelectionListener(event -> {
                if (!event.getValueIsAdjusting()) {
                    showSelectedSection();
                }
            });
            navigation.add(searchPanel, BorderLayout.NORTH);
            navigation.add(new JScrollPane(sectionList), BorderLayout.CENTER);

            JPanel article = new JPanel(new BorderLayout(0, 10));
            article.setBackground(Color.WHITE);
            article.setBorder(BorderFactory.createCompoundBorder(
                    BorderFactory.createLineBorder(new Color(210, 218, 228)),
                    BorderFactory.createEmptyBorder(16, 18, 16, 18)));
            sectionTitle.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 20));
            sectionContent.setEditable(false);
            sectionContent.setLineWrap(true);
            sectionContent.setWrapStyleWord(true);
            sectionContent.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
            sectionContent.setBackground(Color.WHITE);
            article.add(sectionTitle, BorderLayout.NORTH);
            article.add(new JScrollPane(sectionContent), BorderLayout.CENTER);

            JSplitPane splitPane = new JSplitPane(JSplitPane.HORIZONTAL_SPLIT, navigation, article);
            splitPane.setResizeWeight(0.28);
            splitPane.setDividerLocation(250);
            splitPane.setBorder(null);
            root.add(header, BorderLayout.NORTH);
            root.add(splitPane, BorderLayout.CENTER);
            frame.setContentPane(root);

            filterSections();
            if (!sectionList.isSelectionEmpty()) {
                sectionList.setSelectedIndex(0);
            }
        }

        private void filterSections() {
            String query = searchField.getText().trim().toLowerCase(Locale.ROOT);
            List<String> matchingTitles = new ArrayList<>();
            for (String[] section : SECTIONS) {
                if (query.isEmpty()
                        || section[0].toLowerCase(Locale.ROOT).contains(query)
                        || section[1].toLowerCase(Locale.ROOT).contains(query)) {
                    matchingTitles.add(section[0]);
                }
            }
            sectionList.setListData(matchingTitles.toArray(new String[0]));
            if (!matchingTitles.isEmpty()) {
                sectionList.setSelectedIndex(0);
            } else {
                sectionTitle.setText("Ничего не найдено");
                sectionContent.setText("Попробуйте ввести ключевые слова или фразы названия разделов. Если нет нужного раздела, обратитесь в центр разработки");
            }
        }

        private void showSelectedSection() {
            String selectedTitle = sectionList.getSelectedValue();
            if (selectedTitle == null) {
                return;
            }
            for (String[] section : SECTIONS) {
                if (section[0].equals(selectedTitle)) {
                    sectionTitle.setText(section[0]);
                    sectionContent.setText(section[1].strip());
                    sectionContent.setCaretPosition(0);
                    return;
                }
            }
        }
    }

    private static final class SessionManagerDialog {
        private final JDialog dialog;
        private final Consumer<CompilerSession> onSaved;
        private final SessionTableModel tableModel = new SessionTableModel();
        private final JTable sessionsTable = new JTable(tableModel);
        private final JPanel sessionCards = new JPanel(new CardLayout());
        private final JTextArea sessionDetails = new JTextArea();
        private final JLabel statusLabel = new JLabel("Загрузка сеансов...");
        private final JButton renameButton = new JButton("Переименовать");
        private final JButton deleteButton = new JButton("Удалить");
        private final JButton saveButton = new JButton("Сохранить изменения");
        private final JButton oracleButton = new JButton("Подключить Oracle");
        private final JTextField vectorSearchField = new JTextField(24);
        private final List<Integer> deletedSessionNumbers = new ArrayList<>();
        private final List<JButton> managementButtons = new ArrayList<>();
        private boolean dirty;
        private boolean busy;

        private SessionManagerDialog(JFrame owner, Consumer<CompilerSession> onSaved) {
            this.dialog = new JDialog(owner, "Сеансы использования", true);
            this.onSaved = onSaved;
            buildDialog();
        }

        private void showDialog() {
            loadSessionsAsync();
            dialog.setVisible(true);
        }

        private void buildDialog() {
            dialog.setDefaultCloseOperation(JDialog.DO_NOTHING_ON_CLOSE);
            dialog.setSize(1120, 720);
            dialog.setMinimumSize(new java.awt.Dimension(900, 580));
            dialog.setLocationRelativeTo(dialog.getOwner());

            JPanel root = new JPanel(new BorderLayout(12, 12));
            root.setBorder(BorderFactory.createEmptyBorder(18, 18, 14, 18));
            root.setBackground(new Color(242, 245, 249));

            JPanel header = new JPanel();
            header.setLayout(new BoxLayout(header, BoxLayout.Y_AXIS));
            header.setBackground(new Color(30, 45, 68));
            header.setBorder(BorderFactory.createEmptyBorder(16, 20, 16, 20));
            JLabel title = new JLabel("Сеансы использования");
            title.setForeground(Color.WHITE);
            title.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 24));
            JLabel subtitle = new JLabel("Здесь хранятся сеансы использования компилятора JForge");
            subtitle.setForeground(new Color(220, 229, 241));
            subtitle.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
            subtitle.setBorder(BorderFactory.createEmptyBorder(7, 0, 0, 0));
            header.add(title);
            header.add(subtitle);

            JPanel detailsPanel = new JPanel(new BorderLayout(0, 10));
            detailsPanel.setBackground(Color.WHITE);
            detailsPanel.setBorder(BorderFactory.createCompoundBorder(
                    BorderFactory.createLineBorder(new Color(210, 218, 228)),
                    BorderFactory.createEmptyBorder(14, 14, 14, 14)));
            JLabel detailsTitle = new JLabel("Информация о выбранном сеансе");
            detailsTitle.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 15));
            sessionDetails.setEditable(false);
            sessionDetails.setLineWrap(true);
            sessionDetails.setWrapStyleWord(true);
            sessionDetails.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 13));
            sessionDetails.setBackground(Color.WHITE);
            sessionDetails.setText("Выберите сеанс в таблице.");
            detailsPanel.add(detailsTitle, BorderLayout.NORTH);
            detailsPanel.add(new JScrollPane(sessionDetails), BorderLayout.CENTER);

            JPanel leftPanel = new JPanel(new BorderLayout(0, 12));
            leftPanel.setOpaque(false);
            leftPanel.add(detailsPanel, BorderLayout.CENTER);
            JPanel sessionActions = new JPanel(new GridLayout(1, 2, 8, 0));
            sessionActions.setOpaque(false);
            JButton cancelButton = new JButton("Отмена");
            saveButton.setEnabled(false);
            renameButton.setEnabled(false);
            deleteButton.setEnabled(false);
            saveButton.addActionListener(event -> saveChanges());
            cancelButton.addActionListener(event -> cancelChanges());
            sessionActions.add(saveButton);
            sessionActions.add(cancelButton);
            leftPanel.add(sessionActions, BorderLayout.SOUTH);

            JPanel sessionToolbar = new JPanel(new FlowLayout(FlowLayout.LEFT, 8, 6));
            sessionToolbar.setBackground(root.getBackground());
            addManagementButton(sessionToolbar, "Создать сеанс", this::createSession);
            addManagementButton(sessionToolbar, renameButton, this::renameSelectedSession);
            addManagementButton(sessionToolbar, deleteButton, this::deleteSelectedSession);
            addManagementButton(sessionToolbar, "Обновить список", this::refreshSessions);
            vectorSearchField.putClientProperty("JTextField.placeholderText", "Запрос или текст кода");
            sessionToolbar.add(vectorSearchField);
            addManagementButton(sessionToolbar, "Вектор с помощью ИИ", this::runVectorSearch);
            oracleButton.setText(databaseConnection == null ? "Подключить Oracle" : "Oracle успешно подключена");
            oracleButton.setEnabled(databaseConnection == null);
            addManagementButton(sessionToolbar, oracleButton, this::connectOracle);

            sessionsTable.setFillsViewportHeight(true);
            sessionsTable.setRowHeight(26);
            sessionsTable.setSelectionMode(javax.swing.ListSelectionModel.SINGLE_SELECTION);
            sessionsTable.getColumnModel().getColumn(0).setPreferredWidth(42);
            sessionsTable.getColumnModel().getColumn(1).setPreferredWidth(180);
            sessionsTable.getColumnModel().getColumn(2).setPreferredWidth(75);
            sessionsTable.getColumnModel().getColumn(3).setPreferredWidth(95);
            sessionsTable.getColumnModel().getColumn(4).setPreferredWidth(85);
            sessionsTable.getColumnModel().getColumn(5).setPreferredWidth(125);
            sessionsTable.getSelectionModel().addListSelectionListener(event -> {
                if (!event.getValueIsAdjusting()) {
                    updateSelectedSessionDetails();
                }
            });

            JPanel emptyState = new JPanel(new BorderLayout());
            emptyState.setBackground(Color.WHITE);
            JLabel noSessions = new JLabel("Нет сеансов", JLabel.CENTER);
            noSessions.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 16));
            emptyState.add(noSessions, BorderLayout.CENTER);
            sessionCards.add(emptyState, "empty");
            sessionCards.add(new JScrollPane(sessionsTable), "table");

            JPanel rightPanel = new JPanel(new BorderLayout(0, 6));
            rightPanel.setOpaque(false);
            rightPanel.add(sessionToolbar, BorderLayout.NORTH);
            rightPanel.add(sessionCards, BorderLayout.CENTER);
            JSplitPane splitPane = new JSplitPane(JSplitPane.HORIZONTAL_SPLIT, leftPanel, rightPanel);
            splitPane.setResizeWeight(0.32);
            splitPane.setDividerLocation(340);
            splitPane.setBorder(null);

            statusLabel.setBorder(BorderFactory.createEmptyBorder(3, 2, 0, 2));
            root.add(header, BorderLayout.NORTH);
            root.add(splitPane, BorderLayout.CENTER);
            root.add(statusLabel, BorderLayout.SOUTH);
            dialog.setContentPane(root);

            dialog.addWindowListener(new WindowAdapter() {
                @Override
                public void windowClosing(WindowEvent event) {
                    cancelChanges();
                }
            });
        }

        private void addManagementButton(JPanel toolbar, String label, Runnable action) {
            addManagementButton(toolbar, new JButton(label), action);
        }

        private void addManagementButton(JPanel toolbar, JButton button, Runnable action) {
            button.addActionListener(event -> action.run());
            toolbar.add(button);
            managementButtons.add(button);
        }

        private void loadSessionsAsync() {
            setBusy(true, "Загрузка сеансов...");
            SwingWorker<SessionLoadResult, Void> worker = new SwingWorker<SessionLoadResult, Void>() {
                @Override
                protected SessionLoadResult doInBackground() throws IOException {
                    return loadSessionsForDialog();
                }

                @Override
                protected void done() {
                    try {
                        SessionLoadResult result = get();
                        tableModel.setSessions(result.sessions);
                        dirty = false;
                        deletedSessionNumbers.clear();
                        updateEmptyState();
                        selectInitialRow();
                        statusLabel.setText(result.warning.isEmpty()
                                ? (databaseConnection == null
                                ? "Локальное хранилище; Oracle не подключена."
                                : "Сеансы синхронизированы с Oracle.")
                                : result.warning);
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        showLoadError("Загрузка списка сеансов прервана.");
                    } catch (ExecutionException e) {
                        Throwable cause = e.getCause();
                        showLoadError(cause == null ? e.getMessage() : cause.getMessage());
                    } finally {
                        setBusy(false, statusLabel.getText());
                        updateButtons();
                    }
                }
            };
            worker.execute();
        }

        private void selectInitialRow() {
            if (tableModel.getRowCount() == 0) {
                updateSelectedSessionDetails();
                return;
            }
            int activeRow = tableModel.findActiveRow();
            sessionsTable.setRowSelectionInterval(activeRow < 0 ? 0 : activeRow,
                    activeRow < 0 ? 0 : activeRow);
        }

        private void updateEmptyState() {
            CardLayout layout = (CardLayout) sessionCards.getLayout();
            if (tableModel.getRowCount() == 0) {
                layout.show(sessionCards, "empty");
            } else {
                layout.show(sessionCards, "table");
            }
            updateButtons();
        }

        private void updateSelectedSessionDetails() {
            int selectedRow = sessionsTable.getSelectedRow();
            if (selectedRow < 0 || tableModel.getRowCount() == 0) {
                sessionDetails.setText(tableModel.getRowCount() == 0
                        ? "Нет сеансов для отображения." : "Выберите сеанс в таблице.");
                updateButtons();
                return;
            }
            CompilerSession session = tableModel.getSession(sessionsTable.convertRowIndexToModel(selectedRow));
            StringBuilder details = new StringBuilder();
            details.append("Название: ").append(session.title)
                    .append("\nНомер: ").append(session.number)
                    .append("\nДата: ").append(SESSION_DATE_FORMAT.withZone(ZoneId.systemDefault())
                            .format(session.usedAt).substring(0, 10))
                    .append("\nВремя: ").append(SESSION_DATE_FORMAT.format(session.usedAt).substring(11))
                    .append("\nИспользуется: ").append(session.active ? "Да" : "Нет")
                    .append("\n\nКоманды сеанса:");
            if (session.commands.isEmpty()) {
                details.append("\nКоманд пока нет.");
            } else {
                for (String command : session.commands) {
                    details.append("\n• ").append(command);
                }
            }
            sessionDetails.setText(details.toString());
            sessionDetails.setCaretPosition(0);
            updateButtons();
        }

        private void updateButtons() {
            boolean hasSelection = sessionsTable.getSelectedRow() >= 0
                    && tableModel.getRowCount() > 0;
            renameButton.setEnabled(!busy && hasSelection);
            deleteButton.setEnabled(!busy && hasSelection);
            saveButton.setEnabled(!busy && dirty);
            for (JButton button : managementButtons) {
                button.setEnabled(!busy);
            }
            renameButton.setEnabled(!busy && hasSelection);
            deleteButton.setEnabled(!busy && hasSelection);
            saveButton.setEnabled(!busy && dirty);
        }

        private void createSession() {
            CompilerSession session = new CompilerSession();
            session.title = "Новый сеанс";
            if (tableModel.findActiveRow() < 0) {
                session.active = true;
            }
            tableModel.addSession(session);
            dirty = true;
            updateEmptyState();
            int row = tableModel.getRowCount() - 1;
            sessionsTable.setRowSelectionInterval(row, row);
        }

        private void renameSelectedSession() {
            CompilerSession session = getSelectedSession();
            if (session == null) {
                return;
            }
            String title = JOptionPane.showInputDialog(dialog, "Введите новое название сеанса:",
                    session.title);
            if (title == null) {
                return;
            }
            if (title.trim().isEmpty()) {
                JOptionPane.showMessageDialog(dialog, "Название сеанса не может быть пустым.",
                        "Некорректное название", JOptionPane.WARNING_MESSAGE);
                return;
            }
            session.title = title.trim();
            session.usedAt = Instant.now();
            dirty = true;
            tableModel.refreshSession(sessionsTable.convertRowIndexToModel(sessionsTable.getSelectedRow()));
            updateSelectedSessionDetails();
        }

        private void deleteSelectedSession() {
            int selectedRow = sessionsTable.getSelectedRow();
            CompilerSession session = getSelectedSession();
            if (session == null) {
                return;
            }
            int answer = JOptionPane.showConfirmDialog(dialog,
                    "Удалить сеанс «" + session.title + "» №" + session.number + "?",
                    "Удаление сеанса", JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE);
            if (answer != JOptionPane.YES_OPTION) {
                return;
            }
            if (session.number > 0) {
                deletedSessionNumbers.add(session.number);
            }
            tableModel.removeSession(sessionsTable.convertRowIndexToModel(selectedRow));
            dirty = true;
            updateEmptyState();
            if (tableModel.getRowCount() > 0) {
                int nextRow = Math.min(selectedRow, tableModel.getRowCount() - 1);
                if (tableModel.findActiveRow() < 0) {
                    tableModel.setValueAt(Boolean.TRUE, nextRow, 5);
                }
                sessionsTable.setRowSelectionInterval(nextRow, nextRow);
            } else {
                updateSelectedSessionDetails();
            }
        }

        private void refreshSessions() {
            if (dirty) {
                int answer = JOptionPane.showConfirmDialog(dialog,
                        "Отменить несохранённые изменения и обновить список?",
                        "Обновление сеансов", JOptionPane.YES_NO_OPTION, JOptionPane.QUESTION_MESSAGE);
                if (answer != JOptionPane.YES_OPTION) {
                    return;
                }
            }
            loadSessionsAsync();
        }

        private void runVectorSearch() {
            String query = vectorSearchField.getText().trim();
            if (query.isEmpty()) {
                JOptionPane.showMessageDialog(dialog,
                        "Введите запрос или текст фрагмента кода.",
                        "Векторный поиск", JOptionPane.INFORMATION_MESSAGE);
                vectorSearchField.requestFocusInWindow();
                return;
            }
            if (databaseConnection == null) {
                JOptionPane.showMessageDialog(dialog,
                        "Сначала подключите Oracle 26ai для поиска по сеансам.",
                        "Векторный поиск", JOptionPane.WARNING_MESSAGE);
                return;
            }

            setBusy(true, "Индексирование и векторный поиск...");
            Thread.startVirtualThread(() -> {
                try {
                    ensureSessionTable();
                    indexSessionVectors();
                    List<Double> queryVector = requestOllamaEmbedding(query);
                    String vectorJson = embeddingJson(queryVector);
                    String sql = """
                            SELECT SESSION_NUMBER, TITLE, USED_AT, COMMANDS,
                                   VECTOR_DISTANCE(SEARCH_VECTOR, TO_VECTOR(?), COSINE) AS DISTANCE
                            FROM JFORGE_COMPILER_SESSIONS
                            WHERE SEARCH_VECTOR IS NOT NULL
                            ORDER BY DISTANCE
                            FETCH FIRST 10 ROWS ONLY
                            """;
                    List<String> results = new ArrayList<>();
                    try (PreparedStatement statement = databaseConnection.prepareStatement(sql)) {
                        statement.setString(1, vectorJson);
                        try (ResultSet result = statement.executeQuery()) {
                            int position = 1;
                            while (result.next()) {
                                String title = result.getString("TITLE");
                                int number = result.getInt("SESSION_NUMBER");
                                Timestamp usedAt = result.getTimestamp("USED_AT");
                                String commands = clobToString(result.getClob("COMMANDS"));
                                double distance = result.getDouble("DISTANCE");
                                results.add("%d. №%d — %s\n   Дата: %s\n   Расстояние: %.4f\n   Команды: %s"
                                        .formatted(position++, number, title,
                                                usedAt == null ? "-" : usedAt.toLocalDateTime(),
                                                distance,
                                                commands.isBlank() ? "нет" : commands.replace("|", " → ")));
                            }
                        }
                    }
                    SwingUtilities.invokeLater(() -> {
                        String text = results.isEmpty()
                                ? "Похожие сеансы не найдены."
                                : String.join("\n\n", results);
                        JTextArea output = new JTextArea(text);
                        output.setEditable(false);
                        output.setLineWrap(true);
                        output.setWrapStyleWord(true);
                        output.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 13));
                        output.setBorder(BorderFactory.createEmptyBorder(12, 12, 12, 12));
                        output.setCaretPosition(0);
                        JScrollPane scrollPane = new JScrollPane(output);
                        scrollPane.setPreferredSize(new java.awt.Dimension(720, 420));
                        JOptionPane.showMessageDialog(dialog, scrollPane,
                                "Результаты векторного поиска", JOptionPane.INFORMATION_MESSAGE);
                        statusLabel.setText("Векторный поиск завершён.");
                        setBusy(false, statusLabel.getText());
                    });
                } catch (Throwable error) {
                    Throwable cause = error.getCause() == null ? error : error.getCause();
                    SwingUtilities.invokeLater(() -> {
                        statusLabel.setText("Не удалось выполнить векторный поиск.");
                        JOptionPane.showMessageDialog(dialog,
                                cause == null ? "Неизвестная ошибка."
                                        : "Не удалось выполнить векторный поиск:\n" + cause.getMessage(),
                                "Векторный поиск", JOptionPane.ERROR_MESSAGE);
                        setBusy(false, statusLabel.getText());
                    });
                }
            });
        }

        private void connectOracle() {
            if (databaseConnection == null) {
                DatabaseConnectionDialog.showDialog();
            }
            if (databaseConnection != null) {
                oracleButton.setText("Oracle подключена");
                oracleButton.setEnabled(false);
                refreshSessions();
            }
        }

        private void saveChanges() {
            if (!dirty || busy) {
                return;
            }
            List<CompilerSession> sessionsToSave = copySessions(tableModel.sessions);
            for (CompilerSession session : sessionsToSave) {
                if (session.active) {
                    session.usedAt = Instant.now();
                }
            }
            List<Integer> deletedNumbers = new ArrayList<>(deletedSessionNumbers);
            setBusy(true, "Сохранение изменений...");
            SwingWorker<SessionSaveResult, Void> worker = new SwingWorker<SessionSaveResult, Void>() {
                @Override
                protected SessionSaveResult doInBackground() throws IOException {
                    String saveWarning = saveSessionChanges(sessionsToSave, deletedNumbers);
                    SessionLoadResult loadResult = loadSessionsForDialog();
                    String warning = saveWarning;
                    if (!loadResult.warning.isEmpty()) {
                        warning = warning.isEmpty() ? loadResult.warning : warning + " " + loadResult.warning;
                    }
                    return new SessionSaveResult(loadResult.sessions, warning);
                }

                @Override
                protected void done() {
                    try {
                        SessionSaveResult result = get();
                        tableModel.setSessions(result.sessions);
                        dirty = false;
                        deletedSessionNumbers.clear();
                        updateEmptyState();
                        selectInitialRow();
                        statusLabel.setText(result.warning.isEmpty()
                                ? "Изменения сохранены."
                                : result.warning);
                        if (!result.warning.isEmpty()) {
                            JOptionPane.showMessageDialog(dialog, result.warning,
                                    "Сохранение сеансов", JOptionPane.WARNING_MESSAGE);
                        }
                        CompilerSession activeSession = null;
                        for (CompilerSession session : result.sessions) {
                            if (session.active) {
                                activeSession = session;
                                break;
                            }
                        }
                        onSaved.accept(activeSession);
                        dialog.dispose();
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        JOptionPane.showMessageDialog(dialog, "Сохранение было прервано.",
                                "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
                    } catch (ExecutionException e) {
                        Throwable cause = e.getCause();
                        JOptionPane.showMessageDialog(dialog,
                                cause == null ? e.getMessage() : cause.getMessage(),
                                "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
                    } finally {
                        setBusy(false, statusLabel.getText());
                        updateButtons();
                    }
                }
            };
            worker.execute();
        }

        private void cancelChanges() {
            if (busy) {
                return;
            }
            if (dirty) {
                int answer = JOptionPane.showConfirmDialog(dialog,
                        "Отменить все несохранённые изменения?",
                        "Отмена изменений", JOptionPane.YES_NO_OPTION, JOptionPane.QUESTION_MESSAGE);
                if (answer != JOptionPane.YES_OPTION) {
                    return;
                }
            }
            dialog.dispose();
        }

        private CompilerSession getSelectedSession() {
            int selectedRow = sessionsTable.getSelectedRow();
            if (selectedRow < 0) {
                return null;
            }
            return tableModel.getSession(sessionsTable.convertRowIndexToModel(selectedRow));
        }

        private void setBusy(boolean busy, String status) {
            this.busy = busy;
            statusLabel.setText(status);
            sessionsTable.setEnabled(!busy);
            updateButtons();
        }

        private void showLoadError(String message) {
            statusLabel.setText("Не удалось загрузить сеансы.");
            JOptionPane.showMessageDialog(dialog, message, "Ошибка загрузки",
                    JOptionPane.ERROR_MESSAGE);
        }

        private final class SessionTableModel extends DefaultTableModel {
            private final String[] columnNames = {
                "№", "Название", "Номер", "Дата", "Время", "Использовать сеанс"
            };
            private final List<CompilerSession> sessions = new ArrayList<>();

            private SessionTableModel() {
                super();
            }

            @Override
            public int getRowCount() {
                return sessions == null ? 0 : sessions.size();
            }

            @Override
            public int getColumnCount() {
                return columnNames.length;
            }

            @Override
            public String getColumnName(int column) {
                return columnNames[column];
            }

            @Override
            public Class<?> getColumnClass(int column) {
                if (column == 0 || column == 2) {
                    return Integer.class;
                }
                if (column == 5) {
                    return Boolean.class;
                }
                return String.class;
            }

            @Override
            public boolean isCellEditable(int row, int column) {
                return column == 5 && !busy;
            }

            @Override
            public Object getValueAt(int row, int column) {
                CompilerSession session = sessions.get(row);
                return switch (column) {
                    case 0 -> row + 1;
                    case 1 -> session.title;
                    case 2 -> session.number == 0 ? null : session.number;
                    case 3 -> DateTimeFormatter.ofPattern("yyyy-MM-dd")
                            .withZone(ZoneId.systemDefault()).format(session.usedAt);
                    case 4 -> DateTimeFormatter.ofPattern("HH:mm:ss")
                            .withZone(ZoneId.systemDefault()).format(session.usedAt);
                    case 5 -> session.active;
                    default -> throw new IndexOutOfBoundsException("неизвестный столбец: " + column);
                };
            }

            @Override
            public void setValueAt(Object value, int row, int column) {
                if (column != 5 || row < 0 || row >= sessions.size()) {
                    return;
                }
                boolean active = Boolean.TRUE.equals(value);
                if (!active && sessions.get(row).active) {
                    return;
                }
                for (CompilerSession session : sessions) {
                    session.active = false;
                }
                if (active) {
                    sessions.get(row).active = true;
                }
                dirty = true;
                fireTableRowsUpdated(0, sessions.size() - 1);
                updateSelectedSessionDetails();
            }

            private void setSessions(List<CompilerSession> loadedSessions) {
                sessions.clear();
                sessions.addAll(copySessions(loadedSessions));
                fireTableDataChanged();
            }

            private CompilerSession getSession(int row) {
                return sessions.get(row);
            }

            private void addSession(CompilerSession session) {
                sessions.add(session);
                fireTableRowsInserted(sessions.size() - 1, sessions.size() - 1);
            }

            private void removeSession(int row) {
                sessions.remove(row);
                fireTableRowsDeleted(row, row);
            }

            private void refreshSession(int row) {
                fireTableRowsUpdated(row, row);
            }

            private int findActiveRow() {
                for (int i = 0; i < sessions.size(); i++) {
                    if (sessions.get(i).active) {
                        return i;
                    }
                }
                return -1;
            }
        }
    }

    private static final class SessionSaveResult {
        private final List<CompilerSession> sessions;
        private final String warning;

        private SessionSaveResult(List<CompilerSession> sessions, String warning) {
            this.sessions = sessions;
            this.warning = warning;
        }
    }

    private static final class TypeClassificationScanner extends TreePathScanner<Void, Void> {
        private final CompilationUnitTree unit;
        private final Trees trees;
        private final SourcePositions positions;
        private final StringBuilder classifications = new StringBuilder();

        private TypeClassificationScanner(CompilationUnitTree unit, Trees trees) {
            this.unit = unit;
            this.trees = trees;
            this.positions = trees.getSourcePositions();
        }

        @Override
        public Void visitClass(com.sun.source.tree.ClassTree tree, Void unused) {
            if (trees.getElement(getCurrentPath()) instanceof TypeElement type) {
                String kind = switch (tree.getKind()) {
                    case CLASS -> "класс";
                    case INTERFACE -> "интерфейс";
                    case ENUM -> "перечисление";
                    case ANNOTATION_TYPE -> "аннотация";
                    case RECORD -> "record";
                    default -> tree.getKind().name();
                };
                append("Тип данных (" + kind + ")", type.getQualifiedName().toString(),
                        type.asType().toString(), tree);
            }
            return super.visitClass(tree, unused);
        }

        @Override
        public Void visitMethod(com.sun.source.tree.MethodTree tree, Void unused) {
            if (trees.getElement(getCurrentPath()) instanceof ExecutableElement method) {
                boolean constructor = method.getKind() == ElementKind.CONSTRUCTOR;
                StringBuilder signature = new StringBuilder();
                if (constructor) {
                    Element owner = method.getEnclosingElement();
                    signature.append(owner.getSimpleName());
                } else {
                    signature.append(method.getSimpleName());
                }
                signature.append('(');
                for (int i = 0; i < method.getParameters().size(); i++) {
                    if (i > 0) {
                        signature.append(", ");
                    }
                    signature.append(method.getParameters().get(i).asType());
                }
                signature.append(')');
                if (!constructor) {
                    signature.append(" -> ").append(method.getReturnType());
                }
                append(constructor ? "Конструктор" : "Функция", signature.toString(), "", tree);
            }
            return super.visitMethod(tree, unused);
        }

        @Override
        public Void visitVariable(com.sun.source.tree.VariableTree tree, Void unused) {
            if (trees.getElement(getCurrentPath()) instanceof VariableElement variable) {
                append(variableKind(variable.getKind()), variable.getSimpleName().toString(),
                        variable.asType().toString(), tree);
            }
            return super.visitVariable(tree, unused);
        }

        private String variableKind(ElementKind kind) {
            if (kind == ElementKind.FIELD) {
                return "Поле";
            }
            if (kind == ElementKind.PARAMETER) {
                return "Параметр";
            }
            if (kind == ElementKind.LOCAL_VARIABLE) {
                return "Локальная переменная";
            }
            if (kind == ElementKind.ENUM_CONSTANT) {
                return "Константа перечисления";
            }
            return "Переменная";
        }

        private void append(String category, String name, String type, Tree tree) {
            long start = positions.getStartPosition(unit, tree);
            long line = start < 0 ? -1 : unit.getLineMap().getLineNumber(start);
            classifications.append(category).append(": ").append(name);
            if (!type.isEmpty()) {
                classifications.append(" -> ").append(type);
            }
            if (line > 0) {
                classifications.append(" [строка ").append(line).append(']');
            }
            classifications.append('\n');
        }

        private String getClassifications() {
            return classifications.toString();
        }
    }

    private static final class SqlConsoleWindow {
        private final JFrame frame = new JFrame("SQL-консоль");
        private final JTextArea sqlInput = new JTextArea();
        private final JTextArea status = new JTextArea();
        private final JTable resultTable = new JTable(new DefaultTableModel());
        private final JButton executeButton = new JButton("Выполнить");

        private SqlConsoleWindow() {
            frame.setDefaultCloseOperation(JFrame.DISPOSE_ON_CLOSE);
            applyGuiAppIcon(frame);
            frame.setLayout(new BorderLayout(8, 8));

            JPanel header = new JPanel();
            header.setLayout(new BoxLayout(header, BoxLayout.Y_AXIS));
            header.setBackground(new Color(30, 45, 68));
            header.setBorder(BorderFactory.createEmptyBorder(16, 20, 16, 20));

            JLabel title = new JLabel("Добро пожаловать в SQL-консоль Oracle SQL");
            title.setForeground(Color.WHITE);
            title.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 24));

            JLabel subtitle = new JLabel("<html><div style='width: 820px;'>Ваша мощная SQL-консоль с поддержкой "
                    + "Oracle SQL для анализа данных, постройки таблиц и другое</div></html>");
            subtitle.setForeground(new Color(220, 229, 241));
            subtitle.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
            subtitle.setBorder(BorderFactory.createEmptyBorder(8, 0, 0, 0));

            header.add(title);
            header.add(subtitle);

            sqlInput.setLineWrap(true);
            sqlInput.setWrapStyleWord(true);
            sqlInput.setBorder(BorderFactory.createEmptyBorder(8, 8, 8, 8));
            JScrollPane sqlScroll = new JScrollPane(sqlInput);
            sqlScroll.setBorder(BorderFactory.createTitledBorder("SQL-запрос"));
            sqlScroll.setPreferredSize(new java.awt.Dimension(700, 180));

            JPanel top = new JPanel(new BorderLayout());
            top.add(header, BorderLayout.NORTH);
            top.add(sqlScroll, BorderLayout.CENTER);

            JPanel buttons = new JPanel(new FlowLayout(FlowLayout.RIGHT));
            JButton clearButton = new JButton("Очистить");
            clearButton.addActionListener(event -> sqlInput.setText(""));
            executeButton.addActionListener(event -> executeSql());
            buttons.add(executeButton);
            buttons.add(clearButton);
            top.add(buttons, BorderLayout.SOUTH);

            JScrollPane tableScroll = new JScrollPane(resultTable);
            tableScroll.setBorder(BorderFactory.createTitledBorder("Результат"));
            status.setEditable(false);
            status.setRows(3);
            status.setBorder(BorderFactory.createEmptyBorder(6, 8, 6, 8));
            JScrollPane statusScroll = new JScrollPane(status);
            statusScroll.setBorder(BorderFactory.createTitledBorder("Сообщения"));
            statusScroll.setPreferredSize(new java.awt.Dimension(700, 90));

            JPanel bottom = new JPanel(new BorderLayout(8, 8));
            bottom.add(tableScroll, BorderLayout.CENTER);
            bottom.add(statusScroll, BorderLayout.SOUTH);

            frame.add(top, BorderLayout.NORTH);
            frame.add(bottom, BorderLayout.CENTER);
            frame.setSize(900, 650);
            frame.setLocationRelativeTo(null);

            sqlInput.getInputMap(JComponent.WHEN_FOCUSED)
                    .put(KeyStroke.getKeyStroke(KeyEvent.VK_F5, 0), "execute-sql");
            sqlInput.getInputMap(JComponent.WHEN_FOCUSED)
                    .put(KeyStroke.getKeyStroke(KeyEvent.VK_ENTER, InputEvent.CTRL_DOWN_MASK), "execute-sql");
            sqlInput.getActionMap().put("execute-sql", new AbstractAction() {
                @Override
                public void actionPerformed(java.awt.event.ActionEvent event) {
                    executeSql();
                }
            });
        }

        private static void showWindow() {
            new SqlConsoleWindow().frame.setVisible(true);
        }

        private void executeSql() {
            String sql = sqlInput.getText().trim();
            if (sql.isEmpty()) {
                status.setText("Введите SQL-запрос.");
                return;
            }
            if (databaseConnection == null) {
                status.setText("База данных не подключена.");
                return;
            }

            executeButton.setEnabled(false);
            status.setText("Выполнение...");
            SwingWorker<SqlExecutionResult, Void> worker =
                    new SwingWorker<SqlExecutionResult, Void>() {
                        @Override
                        protected SqlExecutionResult doInBackground() throws Exception {
                            return executeSql(sql);
                        }

                        @Override
                        protected void done() {
                            executeButton.setEnabled(true);
                            try {
                                SqlExecutionResult result = get();
                                DefaultTableModel model = new DefaultTableModel(
                                        result.rows.toArray(Object[][]::new),
                                        result.columnNames);
                                resultTable.setModel(model);
                                status.setText(result.status);
                            } catch (InterruptedException e) {
                                Thread.currentThread().interrupt();
                                status.setText("Выполнение было прервано.");
                            } catch (java.util.concurrent.ExecutionException e) {
                                Throwable cause = e.getCause();
                                status.setText("Ошибка SQL: "
                                        + (cause.getMessage() == null
                                        ? cause.getClass().getSimpleName() : cause.getMessage()));
                            }
                        }
                    };
            worker.execute();
        }

        private static SqlExecutionResult executeSql(String sql) throws SQLException {
            SqlExecutionResult result = new SqlExecutionResult();
            try (Statement statement = databaseConnection.createStatement()) {
                boolean hasResultSet = statement.execute(sql);
                int operation = 1;
                while (true) {
                    if (hasResultSet) {
                        try (ResultSet resultSet = statement.getResultSet()) {
                            appendResultSet(resultSet, result);
                        }
                    } else {
                        int updateCount = statement.getUpdateCount();
                        if (updateCount >= 0) {
                            if (!result.status.isEmpty()) {
                                result.status += "\n";
                            }
                            result.status += "Запрос " + operation + ": затронуто строк: " + updateCount;
                        }
                    }
                    if (!statement.getMoreResults()) {
                        if (statement.getUpdateCount() == -1) {
                            break;
                        }
                        hasResultSet = false;
                        operation++;
                        continue;
                    }
                    hasResultSet = true;
                    operation++;
                }
            }
            if (result.status.isEmpty()) {
                result.status = "Запрос выполнен.";
            }
            return result;
        }

        private static void appendResultSet(ResultSet resultSet, SqlExecutionResult result)
                throws SQLException {
            ResultSetMetaData metaData = resultSet.getMetaData();
            int columnCount = metaData.getColumnCount();
            String[] columns = new String[columnCount];
            for (int i = 0; i < columnCount; i++) {
                columns[i] = metaData.getColumnLabel(i + 1);
            }
            result.columnNames = columns;
            result.rows.clear();
            int rowCount = 0;
            while (resultSet.next() && rowCount < 1000) {
                Object[] row = new Object[columnCount];
                for (int i = 0; i < columnCount; i++) {
                    row[i] = resultSet.getObject(i + 1);
                }
                result.rows.add(row);
                rowCount++;
            }
            result.status = "Строк показано: " + rowCount;
        }
    }

    private static final class SqlExecutionResult {
        private String[] columnNames = new String[0];
        private final java.util.ArrayList<Object[]> rows = new java.util.ArrayList<>();
        private String status = "";
    }

    private static final class SupportCenterDialog {
        private static final String[] REQUEST_TYPES = {
            "Благодарность",
            "Проблема",
            "Предложить идею",
            "Вопрос"
        };

        private static final String[] MAIL_CLIENTS = {
            "Microsoft Outlook",
            "Microsoft Outlook (новый)",
            "Mail",
            "Google Gmail",
            "Yahoo!",
            "Яндекс Почта",
            "Браузер",
            "Другое"
        };

        private final JDialog dialog;
        private final JTextField nameField = new JTextField();
        private final JTextField emailField = new JTextField();
        private final JComboBox<String> typeField = new JComboBox<>(REQUEST_TYPES);
        private final JTextField subjectField = new JTextField();
        private final JTextArea descriptionField = new JTextArea(5, 30);

        private SupportCenterDialog(JFrame owner) {
            dialog = new JDialog(owner, "Служба поддержки", true);
            dialog.setDefaultCloseOperation(JDialog.DISPOSE_ON_CLOSE);
            dialog.setLayout(new BorderLayout());
            dialog.setMinimumSize(new java.awt.Dimension(760, 720));
            dialog.setSize(820, 760);
            dialog.setLocationRelativeTo(owner);

            dialog.add(createBanner(), BorderLayout.NORTH);
            dialog.add(new JScrollPane(createContent()), BorderLayout.CENTER);
            dialog.add(createButtons(), BorderLayout.SOUTH);
        }

        private static void showDialog(JFrame owner) {
            new SupportCenterDialog(owner).dialog.setVisible(true);
        }

        private JPanel createBanner() {
            JPanel banner = new JPanel(new BorderLayout()) {
                @Override
                protected void paintComponent(Graphics graphics) {
                    super.paintComponent(graphics);
                    try {
                        BufferedImage image = loadGuiSwingImage("форма-службы-поддержки.png");
                        graphics.drawImage(image, 0, 0, getWidth(), getHeight(), this);
                    } catch (IOException ignored) {
                    }
                }
            };
            banner.setPreferredSize(new java.awt.Dimension(820, 246));
            return banner;
        }

        private JPanel createContent() {
            JPanel content = new JPanel();
            content.setLayout(new BoxLayout(content, BoxLayout.Y_AXIS));
            content.setBorder(BorderFactory.createEmptyBorder(18, 24, 18, 24));
            content.setBackground(Color.WHITE);

            JLabel title = new JLabel(
                    "<html><div style='width: 700px;'>Добро пожаловать в службу поддержки "
                            + "Shainn Systems Support Center</div></html>");
            title.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 20));
            title.setAlignmentX(Component.LEFT_ALIGNMENT);
            content.add(title);
            content.add(Box.createVerticalStrut(8));

            JLabel subtitle = new JLabel(
                    "<html><div style='width: 700px;'>Мы готовы вам помочь! Пожалуйста, заполните форму "
                            + "чтобы связаться с нами. Или вы сможете заполнить форму обратной связи с центром "
                            + "разработки, по ссылке на вверху баннера. Ваш запрос после отправки будет передан "
                            + "в базу данных.</div></html>");
            subtitle.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 13));
            subtitle.setAlignmentX(Component.LEFT_ALIGNMENT);
            content.add(subtitle);
            content.add(Box.createVerticalStrut(16));

            JPanel form = new JPanel(new GridLayout(0, 2, 10, 10));
            form.setOpaque(false);
            form.setAlignmentX(Component.LEFT_ALIGNMENT);
            form.setMaximumSize(new java.awt.Dimension(Integer.MAX_VALUE, 170));
            form.add(new JLabel("Имя"));
            form.add(nameField);
            form.add(new JLabel("E-mail"));
            form.add(emailField);
            form.add(new JLabel("Тип"));
            form.add(typeField);
            form.add(new JLabel("Тема"));
            form.add(subjectField);
            content.add(form);
            content.add(Box.createVerticalStrut(12));

            JLabel descriptionLabel = new JLabel("Описание");
            descriptionLabel.setAlignmentX(Component.LEFT_ALIGNMENT);
            content.add(descriptionLabel);
            content.add(Box.createVerticalStrut(5));

            descriptionField.setLineWrap(true);
            descriptionField.setWrapStyleWord(true);
            descriptionField.setBorder(BorderFactory.createCompoundBorder(
                    BorderFactory.createLineBorder(new Color(180, 180, 180)),
                    BorderFactory.createEmptyBorder(8, 8, 8, 8)));
            JScrollPane descriptionScroll = new JScrollPane(descriptionField);
            descriptionScroll.setAlignmentX(Component.LEFT_ALIGNMENT);
            descriptionScroll.setMaximumSize(new java.awt.Dimension(Integer.MAX_VALUE, 150));
            content.add(descriptionScroll);
            return content;
        }

        private JPanel createButtons() {
            JPanel buttons = new JPanel(new BorderLayout());
            buttons.setBorder(BorderFactory.createEmptyBorder(8, 16, 12, 16));

            JButton settings = new JButton("Настройки почтового клиента");
            settings.addActionListener(event -> MailClientSettingsDialog.showDialog(dialog));

            JPanel left = new JPanel(new FlowLayout(FlowLayout.LEFT, 0, 0));
            left.add(settings);

            JPanel right = new JPanel(new FlowLayout(FlowLayout.RIGHT, 8, 0));
            JButton send = new JButton("Отправить");
            send.addActionListener(event -> submitRequest());
            JButton cancel = new JButton("Отмена");
            cancel.addActionListener(event -> dialog.dispose());
            right.add(send);
            right.add(cancel);

            buttons.add(left, BorderLayout.WEST);
            buttons.add(right, BorderLayout.EAST);
            return buttons;
        }

        private void submitRequest() {
            String name = nameField.getText().trim();
            String email = emailField.getText().trim();
            String subject = subjectField.getText().trim();
            String description = descriptionField.getText().trim();
            String type = String.valueOf(typeField.getSelectedItem());

            if (name.isEmpty() || email.isEmpty() || subject.isEmpty() || description.isEmpty()) {
                JOptionPane.showMessageDialog(dialog,
                        "Заполните поля «Имя», «E-mail», «Тема» и «Описание».",
                        "Не заполнена форма", JOptionPane.WARNING_MESSAGE);
                return;
            }
            if (!email.matches("^[^\\s@]+@[^\\s@]+\\.[^\\s@]+$")) {
                JOptionPane.showMessageDialog(dialog,
                        "Введите корректный адрес электронной почты.",
                        "Некорректный E-mail", JOptionPane.WARNING_MESSAGE);
                return;
            }
            if (databaseConnection == null) {
                JOptionPane.showMessageDialog(dialog,
                        "Не удалось отправить ваш запрос. Для отправки запроса сначала подключите базу данных через SQL-консоль.",
                        "База данных не подключена", JOptionPane.WARNING_MESSAGE);
                return;
            }

            try {
                saveSupportRequest(name, email, type, subject, description);
                try {
                    openSupportEmail(name, email, type, subject, description);
                } catch (IOException emailError) {
                    JOptionPane.showMessageDialog(dialog,
                            "Запрос сохранён в базе данных, но почтовый клиент не смог открыть письмо:\n"
                                    + emailError.getMessage(),
                            "Почтовый клиент", JOptionPane.WARNING_MESSAGE);
                }
                dialog.dispose();
                JOptionPane.showMessageDialog(dialog.getOwner(),
                        "<html><b>Спасибо что вы связались со службой поддержки!</b><br><br>"
                                + "Ваш запрос успешно отправлен и передан в базу данных. Мы уже получили "
                                + "запрос и рассматриваем его. Мы свяжемся с вами в удобное время. "
                                + "Желаем вам хорошего дня!</html>",
                        "Успешное отправление запроса", JOptionPane.INFORMATION_MESSAGE);
            } catch (SQLException e) {
                JOptionPane.showMessageDialog(dialog,
                        "Не удалось сохранить запрос: " + e.getMessage(),
                        "Ошибка отправки", JOptionPane.ERROR_MESSAGE);
            }
        }

        private static synchronized void saveSupportRequest(
                String name, String email, String type, String subject, String description)
                throws SQLException {
            try (PreparedStatement statement = databaseConnection.prepareStatement(
                    "SELECT COUNT(*) FROM USER_TABLES WHERE TABLE_NAME = 'JFORGE_SUPPORT_REQUESTS'")) {
                try (ResultSet result = statement.executeQuery()) {
                    result.next();
                    if (result.getInt(1) == 0) {
                        try (Statement create = databaseConnection.createStatement()) {
                            create.executeUpdate("CREATE TABLE JFORGE_SUPPORT_REQUESTS ("
                                    + "REQUEST_ID NUMBER PRIMARY KEY, "
                                    + "REQUEST_NAME VARCHAR2(200 CHAR) NOT NULL, "
                                    + "EMAIL VARCHAR2(320 CHAR) NOT NULL, "
                                    + "REQUEST_TYPE VARCHAR2(100 CHAR) NOT NULL, "
                                    + "SUBJECT VARCHAR2(500 CHAR) NOT NULL, "
                                    + "DESCRIPTION CLOB NOT NULL, "
                                    + "CREATED_AT TIMESTAMP DEFAULT SYSTIMESTAMP NOT NULL)");
                        }
                        try (Statement sequence = databaseConnection.createStatement()) {
                            sequence.executeUpdate(
                                    "CREATE SEQUENCE JFORGE_SUPPORT_REQUEST_SEQ START WITH 1 INCREMENT BY 1");
                        }
                    }
                }
            }

            try (PreparedStatement statement = databaseConnection.prepareStatement(
                    "INSERT INTO JFORGE_SUPPORT_REQUESTS "
                            + "(REQUEST_ID, REQUEST_NAME, EMAIL, REQUEST_TYPE, SUBJECT, DESCRIPTION) "
                            + "VALUES (JFORGE_SUPPORT_REQUEST_SEQ.NEXTVAL, ?, ?, ?, ?, ?)")) {
                statement.setString(1, name);
                statement.setString(2, email);
                statement.setString(3, type);
                statement.setString(4, subject);
                statement.setString(5, description);
                statement.executeUpdate();
            }
            if (!databaseConnection.getAutoCommit()) {
                databaseConnection.commit();
            }
        }

        private static void openSupportEmail(
                String name, String email, String type, String subject, String description)
                throws IOException {
            String body = "Имя: " + name + "\n"
                    + "E-mail: " + email + "\n"
                    + "Тип: " + type + "\n"
                    + "Тема: " + subject + "\n\n"
                    + "Описание:\n" + description;
            String selectedClient = MailClientSettings.load().mailClient;

            if ("Google Gmail".equals(selectedClient)) {
                openWebCompose("https://mail.google.com/mail/?view=cm&fs=1"
                        + "&to=" + URLEncoder.encode("belohonov3001@gmail.com", StandardCharsets.UTF_8)
                        + "&su=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                        + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8));
                return;
            }
            if ("Yahoo!".equals(selectedClient)) {
                openWebCompose("https://compose.mail.yahoo.com/"
                        + "?to=" + URLEncoder.encode("belohonov3001@gmail.com", StandardCharsets.UTF_8)
                        + "&subject=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                        + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8));
                return;
            }
            if ("Яндекс Почта".equals(selectedClient)) {
                openWebCompose("https://mail.yandex.ru/compose?"
                        + "to=" + URLEncoder.encode("belohonov3001@gmail.com", StandardCharsets.UTF_8)
                        + "&subject=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                        + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8));
                return;
            }
            if ("Браузер".equals(selectedClient)) {
                openWebCompose("https://outlook.office.com/mail/deeplink/compose"
                        + "?to=" + URLEncoder.encode("belohonov3001@gmail.com", StandardCharsets.UTF_8)
                        + "&subject=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                        + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8));
                return;
            }
            if (!Desktop.isDesktopSupported()
                    || !Desktop.getDesktop().isSupported(Desktop.Action.MAIL)) {
                openWebCompose("https://mail.google.com/mail/?view=cm&fs=1"
                        + "&to=" + URLEncoder.encode("belohonov3001@gmail.com", StandardCharsets.UTF_8)
                        + "&su=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                        + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8));
                return;
            }
            String mailUrl = "mailto:belohonov3001@gmail.com"
                    + "?subject=" + URLEncoder.encode(subject, StandardCharsets.UTF_8)
                    + "&body=" + URLEncoder.encode(body, StandardCharsets.UTF_8);
            Desktop.getDesktop().mail(URI.create(mailUrl));
        }

        private static void openWebCompose(String url) throws IOException {
            if (Desktop.isDesktopSupported()
                    && Desktop.getDesktop().isSupported(Desktop.Action.BROWSE)) {
                Desktop.getDesktop().browse(URI.create(url));
                return;
            }

            String osName = System.getProperty("os.name", "").toLowerCase(Locale.ROOT);
            ProcessBuilder browserProcess;
            if (osName.contains("win")) {
                browserProcess = new ProcessBuilder(
                        "rundll32", "url.dll,FileProtocolHandler", url);
            } else if (osName.contains("mac")) {
                browserProcess = new ProcessBuilder("open", url);
            } else {
                browserProcess = new ProcessBuilder("xdg-open", url);
            }
            try {
                browserProcess.start();
            } catch (IOException error) {
                throw new IOException("Браузер для открытия почтового сервиса недоступен.", error);
            }
        }
    }

    private static final class MailClientSettingsDialog {
        private final JDialog dialog;
        private final JComboBox<String> mailClient;
        private final JComboBox<String> databaseStorage;
        private final JCheckBox sendBySmtp;

        private MailClientSettingsDialog(JDialog owner) {
            dialog = new JDialog(owner, "Настройки почтового клиента", true);
            dialog.setDefaultCloseOperation(JDialog.DISPOSE_ON_CLOSE);
            dialog.setLayout(new BorderLayout(12, 12));
            dialog.setSize(560, 360);
            dialog.setLocationRelativeTo(owner);

            mailClient = new JComboBox<>(SupportCenterDialog.MAIL_CLIENTS);
            databaseStorage = new JComboBox<>();
            sendBySmtp = new JCheckBox("Отправлять запросы через SMTP");

            JPanel heading = new JPanel(new GridLayout(0, 1, 4, 4));
            heading.setBorder(BorderFactory.createEmptyBorder(16, 16, 4, 16));
            JLabel title = new JLabel("Настройки почтового клиента");
            title.setFont(title.getFont().deriveFont(18.0f));
            heading.add(title);
            heading.add(new JLabel("Вы можете настроить отправку запросов, почтовый клиент и др."));
            dialog.add(heading, BorderLayout.NORTH);
            dialog.add(createForm(), BorderLayout.CENTER);
            dialog.add(createButtons(), BorderLayout.SOUTH);
            loadValues();
        }

        private static void showDialog(JDialog owner) {
            new MailClientSettingsDialog(owner).dialog.setVisible(true);
        }

        private JPanel createForm() {
            JPanel form = new JPanel(new GridLayout(0, 2, 10, 12));
            form.setBorder(BorderFactory.createEmptyBorder(12, 16, 12, 16));
            form.add(new JLabel("Почтовый клиент"));
            form.add(mailClient);
            form.add(new JLabel("База данных хранения запросов"));
            form.add(databaseStorage);
            form.add(new JLabel(""));
            form.add(sendBySmtp);
            return form;
        }

        private JPanel createButtons() {
            JPanel buttons = new JPanel(new FlowLayout(FlowLayout.RIGHT));
            buttons.setBorder(BorderFactory.createEmptyBorder(0, 12, 12, 12));
            JButton accept = new JButton("Принять изменения");
            accept.addActionListener(event -> saveValues());
            JButton cancel = new JButton("Отмена");
            cancel.addActionListener(event -> dialog.dispose());
            buttons.add(accept);
            buttons.add(cancel);
            return buttons;
        }

        private void loadValues() {
            MailClientSettings settings = MailClientSettings.load();
            mailClient.setSelectedItem(settings.mailClient);

            List<String> databaseNames = getStorageDatabaseNames();
            for (String databaseName : databaseNames) {
                databaseStorage.addItem(databaseName);
            }
            if (!settings.databaseStorage.isEmpty()
                    && databaseNames.contains(settings.databaseStorage)) {
                databaseStorage.setSelectedItem(settings.databaseStorage);
            }
            sendBySmtp.setSelected(settings.sendBySmtp);
        }

        private void saveValues() {
            MailClientSettings settings = new MailClientSettings();
            settings.mailClient = String.valueOf(mailClient.getSelectedItem());
            settings.databaseStorage = databaseStorage.getSelectedItem() == null
                    ? "" : String.valueOf(databaseStorage.getSelectedItem());
            settings.sendBySmtp = sendBySmtp.isSelected();
            try {
                MailClientSettings.save(settings);
                dialog.dispose();
            } catch (IOException error) {
                JOptionPane.showMessageDialog(dialog,
                        "Не удалось сохранить настройки: " + error.getMessage(),
                        "Ошибка сохранения", JOptionPane.ERROR_MESSAGE);
            }
        }

        private static List<String> getStorageDatabaseNames() {
            List<String> names = new ArrayList<>();
            try {
                DatabaseConnectionDialog.DatabaseSettings saved =
                        DatabaseConnectionDialog.loadSavedSettings();
                if (saved != null && !saved.connectionName.isBlank()
                        && !names.contains(saved.connectionName)) {
                    names.add(saved.connectionName);
                }
            } catch (IOException ignored) {
            }

            if (databaseConnection != null) {
                try {
                    String catalog = databaseConnection.getCatalog();
                    if (catalog != null && !catalog.isBlank() && !names.contains(catalog)) {
                        names.add(catalog);
                    }
                } catch (SQLException ignored) {
                }
            }
            return names;
        }
    }

    private static final class MailClientSettings {
        private String mailClient = "Mail";
        private String databaseStorage = "";
        private boolean sendBySmtp;

        private static MailClientSettings load() {
            MailClientSettings settings = new MailClientSettings();
            if (!Files.isRegularFile(SUPPORT_SETTINGS)) {
                return settings;
            }
            Properties properties = new Properties();
            try (InputStream input = Files.newInputStream(SUPPORT_SETTINGS)) {
                properties.load(input);
            } catch (IOException error) {
                return settings;
            }
            settings.mailClient = properties.getProperty("mailClient", "Mail");
            settings.databaseStorage = properties.getProperty("databaseStorage", "");
            settings.sendBySmtp = Boolean.parseBoolean(properties.getProperty("sendBySmtp", "false"));
            return settings;
        }

        private static void save(MailClientSettings settings) throws IOException {
            Properties properties = new Properties();
            properties.setProperty("mailClient", settings.mailClient);
            properties.setProperty("databaseStorage", settings.databaseStorage);
            properties.setProperty("sendBySmtp", Boolean.toString(settings.sendBySmtp));
            Files.createDirectories(SUPPORT_SETTINGS.getParent());
            try (OutputStream output = Files.newOutputStream(SUPPORT_SETTINGS)) {
                properties.store(output, "JForge Compiler Studio support mail settings");
            }
        }
    }

    private static final class CompilerSettings {
        private String outputDirectory = "out";
        private String release = "";
        private boolean lintEnabled = true;
        private boolean dontShowGuiExitConfirmation;
    }

    private static final class CompilerSettingsDialog {
        private final JDialog dialog = new JDialog((Frame) null, "Настройки компилятора", true);
        private final CompilerSettings settings;
        private final JTextField outputDirectory;
        private final JTextField release;
        private final JCheckBox lintEnabled;

        private CompilerSettingsDialog(CompilerSettings settings) {
            this.settings = settings;
            outputDirectory = new JTextField(settings.outputDirectory, 28);
            release = new JTextField(settings.release, 12);
            lintEnabled = new JCheckBox("Включить предупреждения компилятора (-Xlint:all)",
                    settings.lintEnabled);

            dialog.setDefaultCloseOperation(JDialog.DISPOSE_ON_CLOSE);
            dialog.setLayout(new BorderLayout(12, 12));
            JLabel header = new JLabel("Параметры компиляции");
            header.setFont(header.getFont().deriveFont(18.0f));
            JPanel heading = new JPanel(new GridLayout(0, 1, 4, 4));
            heading.setBorder(BorderFactory.createEmptyBorder(16, 16, 4, 16));
            heading.add(header);
            heading.add(new JLabel("Изменения сохраняются для следующих запусков."));
            dialog.add(heading, BorderLayout.NORTH);
            dialog.add(createForm(), BorderLayout.CENTER);
            dialog.add(createButtons(), BorderLayout.SOUTH);
            dialog.pack();
            dialog.setMinimumSize(dialog.getSize());
            dialog.setLocationRelativeTo(null);
        }

        private static void showDialog(CompilerSettings settings) {
            new CompilerSettingsDialog(settings).dialog.setVisible(true);
        }

        private JPanel createForm() {
            JPanel form = new JPanel(new GridLayout(0, 2, 8, 8));
            form.setBorder(BorderFactory.createEmptyBorder(8, 16, 12, 16));

            JPanel directoryField = new JPanel(new BorderLayout(6, 0));
            directoryField.add(outputDirectory, BorderLayout.CENTER);
            JButton browse = new JButton("Обзор...");
            browse.addActionListener(event -> chooseOutputDirectory());
            directoryField.add(browse, BorderLayout.EAST);
            form.add(new JLabel("Каталог выходных файлов"));
            form.add(directoryField);
            form.add(new JLabel("Целевая версия Java"));
            form.add(release);
            form.add(new JLabel(""));
            form.add(lintEnabled);
            return form;
        }

        private JPanel createButtons() {
            JPanel buttons = new JPanel(new FlowLayout(FlowLayout.RIGHT));
            buttons.setBorder(BorderFactory.createEmptyBorder(0, 12, 12, 12));
            JButton save = new JButton("Сохранить");
            save.addActionListener(event -> saveSettings());
            JButton cancel = new JButton("Отмена");
            cancel.addActionListener(event -> dialog.dispose());
            buttons.add(save);
            buttons.add(cancel);
            return buttons;
        }

        private void chooseOutputDirectory() {
            JFileChooser chooser = new JFileChooser();
            chooser.setFileSelectionMode(JFileChooser.DIRECTORIES_ONLY);
            if (chooser.showOpenDialog(dialog) == JFileChooser.APPROVE_OPTION) {
                outputDirectory.setText(chooser.getSelectedFile().getAbsolutePath());
            }
        }

        private void saveSettings() {
            settings.outputDirectory = outputDirectory.getText().trim();
            settings.release = release.getText().trim();
            settings.lintEnabled = lintEnabled.isSelected();
            try {
                validateCompilerSettings(settings);
                saveCompilerSettings(settings);
                dialog.dispose();
            } catch (IOException | IllegalArgumentException e) {
                JOptionPane.showMessageDialog(dialog, e.getMessage(),
                        "Не удалось сохранить настройки", JOptionPane.ERROR_MESSAGE);
            }
        }
    }

    private static final class DatabaseConnectionDialog {
        private static final String[] DATABASE_TYPES = {
            "Oracle", "Microsoft SQL Server", "PostgreSQL", "SQLite",
            "MySQL / MariaDB", "Другая СУБД (JDBC URL)"
        };
        private static DatabaseFormValues rememberedValues;

        private final JDialog dialog = new JDialog((Frame) null, "Новое подключение к базе данных", true);
        private final JComboBox<String> databaseType = new JComboBox<>(DATABASE_TYPES);
        private final JTextField connectionName = new JTextField();
        private final JTextField username = new JTextField();
        private final JPasswordField password = new JPasswordField();
        private final JCheckBox savePassword = new JCheckBox("Сохранить пароль", true);
        private final JComboBox<String> databaseVersion = new JComboBox<>();
        private final JTextField host = new JTextField();
        private final JTextField port = new JTextField();
        private final JTextField sid = new JTextField();
        private final JTextField globalName = new JTextField();
        private final JTextField alias = new JTextField();
        private final JTextField driverPath = new JTextField();
        private final JTextField jdbcUrl = new JTextField();
        private final JCheckBox withoutUser = new JCheckBox("Использовать базу данных без пользователя");
        private String previousDefaultPort = "1521";

        private DatabaseConnectionDialog() {
            dialog.setDefaultCloseOperation(JDialog.DO_NOTHING_ON_CLOSE);
            dialog.setLayout(new BorderLayout(12, 12));
            dialog.add(createHeader(), BorderLayout.NORTH);
            dialog.add(new JScrollPane(createForm()), BorderLayout.CENTER);
            dialog.add(createButtons(), BorderLayout.SOUTH);
            dialog.setSize(620, 690);
            dialog.setLocationRelativeTo(null);

            databaseType.addActionListener(event -> updateDatabaseOptions());
            withoutUser.addActionListener(event -> updateUserFields());
            dialog.addWindowListener(new WindowAdapter() {
                @Override
                public void windowClosing(WindowEvent event) {
                    confirmCancel();
                }
            });
            restoreRememberedValues();
            updateDatabaseOptions();
            updateUserFields();
        }

        private static void showDialog() {
            new DatabaseConnectionDialog().dialog.setVisible(true);
        }

        private JPanel createHeader() {
            JPanel header = new JPanel(new GridLayout(0, 1, 4, 4));
            header.setBorder(BorderFactory.createEmptyBorder(16, 16, 4, 16));
            JLabel title = new JLabel("Подключиться к базе данных");
            title.setFont(title.getFont().deriveFont(18.0f));
            header.add(title);
            header.add(new JLabel("Пожалуйста, введите данные для подключения базы данных"));
            return header;
        }

        private JPanel createForm() {
            JPanel form = new JPanel(new GridLayout(0, 2, 8, 8));
            form.setBorder(BorderFactory.createEmptyBorder(8, 16, 12, 16));
            addField(form, "Источник базы данных", databaseType);
            addField(form, "Название", connectionName);
            addField(form, "Имя пользователя", username);
            addField(form, "Пароль", password);
            savePassword.setText("Сохранить пароль на этом компьютере (защита Windows)");
            savePassword.setToolTipText(
                    "Пароль будет сохранен в зашифрованном виде с помощью Windows DPAPI.");
            addField(form, "", savePassword);
            databaseVersion.setEditable(true);
            addField(form, "Версия БД", databaseVersion);
            addField(form, "Хост", host);
            addField(form, "Порт", port);
            addField(form, "SID", sid);
            addField(form, "Глобальное имя базы данных", globalName);
            addField(form, "Псевдоним", alias);

            JPanel driverField = new JPanel(new BorderLayout(6, 0));
            driverField.add(driverPath, BorderLayout.CENTER);
            JButton browseButton = new JButton("Обзор...");
            browseButton.addActionListener(event -> chooseDriver());
            driverField.add(browseButton, BorderLayout.EAST);
            addField(form, "JDBC-драйвер", driverField);
            addField(form, "JDBC URL (для другой СУБД)", jdbcUrl);
            addField(form, "", withoutUser);
            return form;
        }

        private JPanel createButtons() {
            JPanel buttons = new JPanel(new FlowLayout(FlowLayout.RIGHT));
            buttons.setBorder(BorderFactory.createEmptyBorder(0, 12, 12, 12));
            JButton checkConnection = new JButton("Проверить подключение");
            checkConnection.addActionListener(event -> startConnection(true));
            JButton done = new JButton("Готово");
            done.addActionListener(event -> startConnection(false));
            JButton cancel = new JButton("Отмена");
            cancel.addActionListener(event -> confirmCancel());
            buttons.add(checkConnection);
            buttons.add(done);
            buttons.add(cancel);
            return buttons;
        }

        private static void addField(JPanel panel, String label, java.awt.Component field) {
            panel.add(new JLabel(label));
            panel.add(field);
        }

        private void chooseDriver() {
            JFileChooser chooser = new JFileChooser();
            chooser.setFileFilter(new FileNameExtensionFilter("JDBC-драйверы (*.jar)", "jar"));
            if (chooser.showOpenDialog(dialog) == JFileChooser.APPROVE_OPTION) {
                driverPath.setText(chooser.getSelectedFile().getAbsolutePath());
            }
        }

        private void updateDatabaseOptions() {
            String selected = (String) databaseType.getSelectedItem();
            String defaultPort = defaultPort(selected);
            if (port.getText().trim().isEmpty() || port.getText().trim().equals(previousDefaultPort)) {
                port.setText(defaultPort);
            }
            previousDefaultPort = defaultPort;

            String[] versions = switch (selected) {
                case "Oracle" -> new String[] {"Не указана", "Oracle 19c", "Oracle 21c", "Oracle 23ai", "Oracle 26ai (рекомендуется)"};
                case "Microsoft SQL Server" -> new String[] {"Не указана", "SQL Server 2019", "SQL Server 2022"};
                case "PostgreSQL" -> new String[] {"Не указана", "PostgreSQL 14", "PostgreSQL 15", "PostgreSQL 16", "PostgreSQL 17"};
                case "SQLite" -> new String[] {"Не указана", "SQLite 3"};
                case "MySQL / MariaDB" -> new String[] {"Не указана", "MySQL 8", "MariaDB 10", "MariaDB 11"};
                default -> new String[] {"Не указана"};
            };
            Object oldVersion = databaseVersion.getSelectedItem();
            databaseVersion.removeAllItems();
            for (String version : versions) {
                databaseVersion.addItem(version);
            }
            if (oldVersion != null) {
                databaseVersion.setSelectedItem(oldVersion);
            }
            host.setToolTipText("Для SQLite укажите здесь путь к файлу базы данных.");
            jdbcUrl.setEnabled("Другая СУБД (JDBC URL)".equals(selected));
        }

        private void updateUserFields() {
            boolean enabled = !withoutUser.isSelected();
            username.setEnabled(enabled);
            password.setEnabled(enabled);
            savePassword.setEnabled(enabled);
        }

        private void restoreRememberedValues() {
            DatabaseFormValues values = rememberedValues;
            if (values == null) {
                try {
                    DatabaseSettings settings = loadSavedSettings();
                    if (settings == null) {
                        return;
                    }
                    values = new DatabaseFormValues(settings);
                } catch (IOException e) {
                    JOptionPane.showMessageDialog(dialog,
                            "Не удалось восстановить сохраненные настройки подключения: " + e.getMessage(),
                            "Ошибка чтения настроек базы данных", JOptionPane.ERROR_MESSAGE);
                    return;
                }
            }
            databaseType.setSelectedItem(values.databaseType);
            connectionName.setText(values.connectionName);
            username.setText(values.username);
            password.setText(values.password);
            savePassword.setSelected(values.savePassword);
            databaseVersion.setSelectedItem(values.databaseVersion);
            host.setText(values.host);
            port.setText(values.port);
            sid.setText(values.sid);
            globalName.setText(values.globalName);
            alias.setText(values.alias);
            driverPath.setText(values.driverPath);
            jdbcUrl.setText(values.jdbcUrl);
            withoutUser.setSelected(values.withoutUser);
        }

        private void startConnection(boolean testOnly) {
            final DatabaseSettings settings;
            try {
                settings = readSettings();
            } catch (IllegalArgumentException e) {
                JOptionPane.showMessageDialog(dialog, e.getMessage(),
                        "Проверьте данные подключения", JOptionPane.WARNING_MESSAGE);
                return;
            }

            JDialog progress = new JDialog(dialog,
                    testOnly ? "Проверка подключения" : "Подключение к базе данных", true);
            JPanel progressPanel = new JPanel(new BorderLayout(10, 10));
            progressPanel.setBorder(BorderFactory.createEmptyBorder(18, 18, 18, 18));
            progressPanel.add(new JLabel(testOnly
                    ? "Проверка доступности базы данных..."
                    : "Проверка данных и установка подключения..."), BorderLayout.NORTH);
            JProgressBar progressBar = new JProgressBar();
            progressBar.setIndeterminate(true);
            progressPanel.add(progressBar, BorderLayout.CENTER);
            progress.setContentPane(progressPanel);
            progress.setDefaultCloseOperation(JDialog.DO_NOTHING_ON_CLOSE);
            progress.pack();
            progress.setLocationRelativeTo(dialog);

            SwingWorker<ConnectionAttempt, Void> worker = new SwingWorker<ConnectionAttempt, Void>() {
                @Override
                protected ConnectionAttempt doInBackground() throws Exception {
                    return connect(settings);
                }

                @Override
                protected void done() {
                    progress.dispose();
                    try {
                        ConnectionAttempt attempt = get();
                        if (testOnly) {
                            String warning = closeConnection(attempt.connection, attempt.driverLoader);
                            String message = "Проверка подключения прошла успешно.";
                            if (!warning.isEmpty()) {
                                message += "\nПредупреждение при закрытии тестового соединения: " + warning;
                            }
                            JOptionPane.showMessageDialog(dialog, message, "Подключение проверено",
                                    JOptionPane.INFORMATION_MESSAGE);
                            return;
                        }

                        Connection previousConnection = databaseConnection;
                        URLClassLoader previousLoader = databaseDriverLoader;
                        databaseConnection = attempt.connection;
                        databaseDriverLoader = attempt.driverLoader;
                        rememberValues(settings);
                        String persistenceWarning = "";
                        try {
                            saveSettings(settings);
                        } catch (IOException e) {
                            persistenceWarning = "\nНе удалось сохранить настройки подключения: " + e.getMessage();
                        }

                        String warning = closeConnection(previousConnection, previousLoader);
                        dialog.dispose();
                        String message = "Подключение к базе данных установлено." + persistenceWarning;
                        if (!warning.isEmpty()) {
                            message += "\nПредупреждение: " + warning;
                        }
                        JOptionPane.showMessageDialog(null, message, "Подключение выполнено",
                                JOptionPane.INFORMATION_MESSAGE);
                    } catch (InterruptedException e) {
                        Thread.currentThread().interrupt();
                        showConnectionError("Проверка подключения была прервана.");
                    } catch (java.util.concurrent.ExecutionException e) {
                        showConnectionError(formatConnectionError(e.getCause(), settings));
                    }
                }
            };
            worker.execute();
            progress.setVisible(true);
        }

        private DatabaseSettings readSettings() {
            DatabaseSettings settings = new DatabaseSettings();
            settings.databaseType = (String) databaseType.getSelectedItem();
            settings.connectionName = connectionName.getText().trim();
            settings.username = username.getText().trim();
            settings.password = new String(password.getPassword());
            settings.savePassword = savePassword.isSelected();
            settings.databaseVersion = (String) databaseVersion.getSelectedItem();
            settings.host = host.getText().trim();
            settings.port = port.getText().trim();
            settings.sid = sid.getText().trim();
            settings.globalName = globalName.getText().trim();
            settings.alias = alias.getText().trim();
            settings.driverPath = driverPath.getText().trim();
            settings.jdbcUrl = jdbcUrl.getText().trim();
            settings.withoutUser = withoutUser.isSelected();

            validateSettings(settings);
            return settings;
        }

        private static void validateSettings(DatabaseSettings settings) {
            if (settings.connectionName == null || settings.connectionName.isEmpty()) {
                throw new IllegalArgumentException("Введите название подключения.");
            }
            if (!settings.withoutUser && (settings.username == null || settings.username.isEmpty())) {
                throw new IllegalArgumentException("Введите имя пользователя или включите режим без пользователя.");
            }
            if (!"SQLite".equals(settings.databaseType)
                    && !"Другая СУБД (JDBC URL)".equals(settings.databaseType)
                    && settings.host.isEmpty()
                    && !("Oracle".equals(settings.databaseType) && !settings.alias.isEmpty())) {
                throw new IllegalArgumentException("Введите хост базы данных.");
            }
            if (!"SQLite".equals(settings.databaseType)
                    && !"Другая СУБД (JDBC URL)".equals(settings.databaseType)) {
                try {
                    int portNumber = Integer.parseInt(settings.port);
                    if (portNumber < 1 || portNumber > 65535) {
                        throw new NumberFormatException();
                    }
                } catch (NumberFormatException e) {
                    throw new IllegalArgumentException("Порт должен быть числом от 1 до 65535.");
                }
            }
            if ("Oracle".equals(settings.databaseType) && settings.sid.isEmpty()
                    && settings.globalName.isEmpty() && settings.alias.isEmpty()) {
                throw new IllegalArgumentException("Для Oracle укажите SID, глобальное имя базы данных или псевдоним.");
            }
            if ("Другая СУБД (JDBC URL)".equals(settings.databaseType)
                    && !settings.jdbcUrl.toLowerCase(Locale.ROOT).startsWith("jdbc:")) {
                throw new IllegalArgumentException("Укажите полный JDBC URL, начинающийся с jdbc:.");
            }
        }

        private static DatabaseSettings loadSavedSettings() throws IOException {
            if (!Files.isRegularFile(DATABASE_SETTINGS)) {
                return null;
            }
            Properties properties = new Properties();
            try (InputStream input = Files.newInputStream(DATABASE_SETTINGS)) {
                properties.load(input);
            }
            DatabaseSettings settings = new DatabaseSettings();
            settings.databaseType = properties.getProperty("databaseType", "");
            settings.connectionName = properties.getProperty("connectionName", "");
            settings.username = properties.getProperty("username", "");
            settings.password = "";
            settings.savePassword = Boolean.parseBoolean(properties.getProperty("savePassword", "false"));
            if (settings.savePassword) {
                String encryptedPassword = properties.getProperty("encryptedPassword", "");
                if (encryptedPassword.isEmpty()) {
                    throw new IOException("В сохраненных настройках отсутствует зашифрованный пароль.");
                }
                settings.password = unprotectPassword(encryptedPassword);
            }
            settings.databaseVersion = properties.getProperty("databaseVersion", "Не указана");
            settings.host = properties.getProperty("host", "");
            settings.port = properties.getProperty("port", "");
            settings.sid = properties.getProperty("sid", "");
            settings.globalName = properties.getProperty("globalName", "");
            settings.alias = properties.getProperty("alias", "");
            settings.driverPath = properties.getProperty("driverPath", "");
            settings.jdbcUrl = properties.getProperty("jdbcUrl", "");
            settings.withoutUser = Boolean.parseBoolean(properties.getProperty("withoutUser", "false"));
            try {
                validateSettings(settings);
            } catch (IllegalArgumentException e) {
                throw new IOException("Некорректные сохраненные настройки: " + e.getMessage(), e);
            }
            return settings;
        }

        private static void restoreSavedConnection()
                throws SQLException, IOException, ReflectiveOperationException {
            if (databaseConnection != null) {
                return;
            }
            DatabaseSettings settings = loadSavedSettings();
            if (settings == null || (!settings.withoutUser && settings.password.isEmpty())) {
                return;
            }
            ConnectionAttempt attempt = connect(settings);
            databaseConnection = attempt.connection;
            databaseDriverLoader = attempt.driverLoader;
        }

        private static void saveSettings(DatabaseSettings settings) throws IOException {
            Properties properties = new Properties();
            properties.setProperty("databaseType", settings.databaseType);
            properties.setProperty("connectionName", settings.connectionName);
            properties.setProperty("username", settings.username);
            boolean persistPassword = settings.savePassword && !settings.password.isEmpty();
            properties.setProperty("savePassword", Boolean.toString(persistPassword));
            properties.setProperty("databaseVersion",
                    settings.databaseVersion == null ? "Не указана" : settings.databaseVersion);
            properties.setProperty("host", settings.host);
            properties.setProperty("port", settings.port);
            properties.setProperty("sid", settings.sid);
            properties.setProperty("globalName", settings.globalName);
            properties.setProperty("alias", settings.alias);
            properties.setProperty("driverPath", settings.driverPath);
            properties.setProperty("jdbcUrl", settings.jdbcUrl);
            properties.setProperty("withoutUser", Boolean.toString(settings.withoutUser));
            if (persistPassword) {
                properties.setProperty("encryptedPassword", protectPassword(settings.password));
            }
            Files.createDirectories(DATABASE_SETTINGS.getParent());
            try (OutputStream output = Files.newOutputStream(DATABASE_SETTINGS)) {
                properties.store(output, "JForge Compiler Studio database connection");
            }
        }

        private static String protectPassword(String password) throws IOException {
            return runDpapiCommand(
                    "Add-Type -AssemblyName System.Security;"
                    + "$bytes=[Convert]::FromBase64String([Console]::In.ReadToEnd());"
                    + "$protected=[Security.Cryptography.ProtectedData]::Protect($bytes,$null,"
                    + "[Security.Cryptography.DataProtectionScope]::CurrentUser);"
                    + "[Console]::Out.Write([Convert]::ToBase64String($protected));",
                    Base64.getEncoder().encodeToString(password.getBytes(StandardCharsets.UTF_8)));
        }

        private static String unprotectPassword(String encryptedPassword) throws IOException {
            String plainText = runDpapiCommand(
                    "Add-Type -AssemblyName System.Security;"
                    + "$bytes=[Convert]::FromBase64String([Console]::In.ReadToEnd());"
                    + "$plain=[Security.Cryptography.ProtectedData]::Unprotect($bytes,$null,"
                    + "[Security.Cryptography.DataProtectionScope]::CurrentUser);"
                    + "[Console]::Out.Write([Convert]::ToBase64String($plain));",
                    encryptedPassword);
            try {
                return new String(Base64.getDecoder().decode(plainText), StandardCharsets.UTF_8);
            } catch (IllegalArgumentException e) {
                throw new IOException("Не удалось расшифровать сохраненный пароль базы данных.", e);
            }
        }

        private static String runDpapiCommand(String script, String input) throws IOException {
            if (!System.getProperty("os.name", "").toLowerCase(Locale.ROOT).contains("win")) {
                throw new IOException("Защищенное сохранение пароля доступно только в Windows.");
            }
            String encodedScript = Base64.getEncoder().encodeToString(
                    script.getBytes(StandardCharsets.UTF_16LE));
            Process process;
            try {
                process = new ProcessBuilder("powershell.exe", "-NoProfile", "-NonInteractive",
                        "-EncodedCommand", encodedScript).start();
            } catch (IOException e) {
                throw new IOException("Не удалось запустить Windows PowerShell для защиты пароля.", e);
            }
            try (OutputStream output = process.getOutputStream()) {
                output.write(input.getBytes(StandardCharsets.UTF_8));
            }
            try {
                if (!process.waitFor(30, TimeUnit.SECONDS)) {
                    process.destroyForcibly();
                    throw new IOException("Превышено время защиты пароля средствами Windows.");
                }
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                process.destroyForcibly();
                throw new IOException("Защита пароля была прервана.", e);
            }
            String output = new String(readAll(process.getInputStream()), StandardCharsets.UTF_8).trim();
            String error = new String(readAll(process.getErrorStream()), StandardCharsets.UTF_8).trim();
            if (process.exitValue() != 0 || output.isEmpty()) {
                throw new IOException("Windows не смогла защитить сохраненный пароль."
                        + (error.isEmpty() ? "" : " " + error));
            }
            return output;
        }

        private static byte[] readAll(InputStream input) throws IOException {
            ByteArrayOutputStream output = new ByteArrayOutputStream();
            byte[] buffer = new byte[1024];
            int count;
            while ((count = input.read(buffer)) != -1) {
                output.write(buffer, 0, count);
            }
            return output.toByteArray();
        }

        private static ConnectionAttempt connect(DatabaseSettings settings)
                throws SQLException, IOException, ReflectiveOperationException {
            String jdbcUrl = createJdbcUrl(settings);
            Properties properties = new Properties();
            if (!settings.withoutUser) {
                properties.setProperty("user", settings.username);
                properties.setProperty("password", settings.password);
            }

            URLClassLoader loader = null;
            try {
                if (!settings.driverPath.isEmpty()) {
                    Path driverFile = Paths.get(settings.driverPath).toAbsolutePath().normalize();
                    if (!Files.isRegularFile(driverFile) || !driverFile.getFileName().toString()
                            .toLowerCase(Locale.ROOT).endsWith(".jar")) {
                        throw new SQLException("JDBC-драйвер не найден или путь не указывает на JAR-файл: "
                                + driverFile);
                    }
                    URL driverUrl = driverFile.toUri().toURL();
                    loader = new URLClassLoader(new URL[] {driverUrl}, compiler.class.getClassLoader());
                    String driverClass = driverClassName(settings.databaseType);
                    if (driverClass == null) {
                        for (Driver driver : ServiceLoader.load(Driver.class, loader)) {
                            Connection connection = driver.connect(jdbcUrl, properties);
                            if (connection != null) {
                                return new ConnectionAttempt(connection, loader);
                            }
                        }
                        throw new SQLException("В указанном JDBC JAR не найден драйвер для URL "
                                + jdbcUrl + ".");
                    }
                    Driver driver = (Driver) Class.forName(driverClass, true, loader)
                            .getDeclaredConstructor().newInstance();
                    Connection connection = driver.connect(jdbcUrl, properties);
                    if (connection == null) {
                        throw new SQLException("JDBC-драйвер не принимает URL: " + jdbcUrl);
                    }
                    return new ConnectionAttempt(connection, loader);
                }

                String driverClass = driverClassName(settings.databaseType);
                if (driverClass != null) {
                    try {
                        Class.forName(driverClass);
                    } catch (ClassNotFoundException e) {
                        throw new SQLException("Не установлен JDBC-драйвер " + driverClass
                                + ". Укажите путь к JDBC JAR-файлу.", e);
                    }
                }
                return new ConnectionAttempt(DriverManager.getConnection(jdbcUrl, properties), null);
            } catch (SQLException | IOException | ReflectiveOperationException e) {
                if (loader != null) {
                    try {
                        loader.close();
                    } catch (IOException closeError) {
                        e.addSuppressed(closeError);
                    }
                }
                throw e;
            }
        }

        private static String createJdbcUrl(DatabaseSettings settings) throws SQLException {
            String host = settings.host;
            String port = settings.port.isEmpty() ? defaultPort(settings.databaseType) : settings.port;
            String name = settings.connectionName;
            if ("Oracle".equals(settings.databaseType)) {
                if (!settings.alias.isEmpty()) {
                    return "jdbc:oracle:thin:@" + settings.alias;
                }
                String service = !settings.globalName.isEmpty() ? settings.globalName : settings.sid;
                if (host.isEmpty()) {
                    throw new SQLException("Для подключения Oracle через имя сервиса или SID требуется хост.");
                }
                if (!settings.globalName.isEmpty()) {
                    return "jdbc:oracle:thin:@//" + host + ":" + port + "/" + service;
                }
                return "jdbc:oracle:thin:@" + host + ":" + port + ":" + service;
            }
            if ("Microsoft SQL Server".equals(settings.databaseType)) {
                return "jdbc:sqlserver://" + host + ":" + port + ";databaseName=" + name;
            }
            if ("PostgreSQL".equals(settings.databaseType)) {
                return "jdbc:postgresql://" + host + ":" + port + "/" + name;
            }
            if ("MySQL / MariaDB".equals(settings.databaseType)) {
                return "jdbc:mysql://" + host + ":" + port + "/" + name;
            }
            if ("SQLite".equals(settings.databaseType)) {
                String databaseFile = !host.isEmpty() ? host : name;
                return "jdbc:sqlite:" + databaseFile;
            }
            if ("Другая СУБД (JDBC URL)".equals(settings.databaseType)) {
                return settings.jdbcUrl;
            }
            throw new SQLException("Неизвестный источник базы данных: " + settings.databaseType);
        }

        private static String driverClassName(String databaseType) {
            if ("Oracle".equals(databaseType)) {
                return "oracle.jdbc.OracleDriver";
            }
            if ("Microsoft SQL Server".equals(databaseType)) {
                return "com.microsoft.sqlserver.jdbc.SQLServerDriver";
            }
            if ("PostgreSQL".equals(databaseType)) {
                return "org.postgresql.Driver";
            }
            if ("SQLite".equals(databaseType)) {
                return "org.sqlite.JDBC";
            }
            if ("MySQL / MariaDB".equals(databaseType)) {
                return "com.mysql.cj.jdbc.Driver";
            }
            return null;
        }

        private static String defaultPort(String databaseType) {
            if ("Microsoft SQL Server".equals(databaseType)) {
                return "1433";
            }
            if ("PostgreSQL".equals(databaseType)) {
                return "5432";
            }
            if ("MySQL / MariaDB".equals(databaseType)) {
                return "3306";
            }
            if ("Oracle".equals(databaseType)) {
                return "1521";
            }
            return null;
        }

        private static String closeConnection(Connection connection, URLClassLoader loader) {
            StringBuilder warning = new StringBuilder();
            if (connection != null) {
                try {
                    connection.close();
                } catch (SQLException e) {
                    warning.append("не удалось закрыть предыдущее подключение: ").append(e.getMessage());
                }
            }
            if (loader != null) {
                try {
                    loader.close();
                } catch (IOException e) {
                    if (warning.length() > 0) {
                        warning.append("; ");
                    }
                    warning.append("не удалось закрыть загрузчик JDBC-драйвера: ").append(e.getMessage());
                }
            }
            return warning.toString();
        }

        private static String formatConnectionError(Throwable error, DatabaseSettings settings) {
            String message = error.getMessage() == null ? error.getClass().getSimpleName() : error.getMessage();
            String lower = message.toLowerCase(Locale.ROOT);
            StringBuilder details = new StringBuilder(message);
            if (hasCause(error, ClassNotFoundException.class)
                    || hasCause(error, NoClassDefFoundError.class)
                    || lower.contains("no suitable driver") || lower.contains("не установлен jdbc-драйвер")) {
                details.append("\nПроверьте наличие совместимого JDBC-драйвера или укажите путь к его JAR-файлу.");
            } else if (lower.contains("refused") || lower.contains("timeout")
                    || lower.contains("unknown host") || lower.contains("connect timed out")) {
                details.append("\nПроверьте хост, порт, доступность сервера и сетевые правила.");
            } else if ("Oracle".equals(settings.databaseType)) {
                details.append("\nПроверьте SID, глобальное имя базы данных, псевдоним и версию Oracle.");
            } else {
                details.append("\nПроверьте имя базы данных, хост, порт, учетные данные и совместимость версии БД.");
            }
            return details.toString();
        }

        private static boolean hasCause(Throwable error, Class<? extends Throwable> type) {
            for (Throwable cause = error; cause != null; cause = cause.getCause()) {
                if (type.isInstance(cause)) {
                    return true;
                }
            }
            return false;
        }

        private void showConnectionError(String message) {
            JOptionPane.showMessageDialog(dialog, message, "Не удалось подключиться. Попробуйте проверить данные подключения и повторить попытку.",
                    JOptionPane.ERROR_MESSAGE);
        }

        private void confirmCancel() {
            Object[] options = {"Да", "Нет"};
            int answer = JOptionPane.showOptionDialog(dialog,
                    "Закрыть окно подключения без изменений? Уже сохраненные настройки останутся.",
                    "Подтверждение отмены", JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE,
                    null, options, options[1]);
            if (answer == 0) {
                rememberedValues = null;
                dialog.dispose();
            }
        }

        private void rememberValues(DatabaseSettings settings) {
            rememberedValues = new DatabaseFormValues(settings);
        }

        private static final class DatabaseSettings {
            private String databaseType;
            private String connectionName;
            private String username;
            private String password;
            private boolean savePassword;
            private String databaseVersion;
            private String host;
            private String port;
            private String sid;
            private String globalName;
            private String alias;
            private String driverPath;
            private String jdbcUrl;
            private boolean withoutUser;
        }

        private static final class ConnectionAttempt {
            private final Connection connection;
            private final URLClassLoader driverLoader;

            private ConnectionAttempt(Connection connection, URLClassLoader driverLoader) {
                this.connection = connection;
                this.driverLoader = driverLoader;
            }
        }

        private static final class DatabaseFormValues {
            private final String databaseType;
            private final String connectionName;
            private final String username;
            private final String password;
            private final boolean savePassword;
            private final String databaseVersion;
            private final String host;
            private final String port;
            private final String sid;
            private final String globalName;
            private final String alias;
            private final String driverPath;
            private final String jdbcUrl;
            private final boolean withoutUser;

            private DatabaseFormValues(DatabaseSettings settings) {
                databaseType = settings.databaseType;
                connectionName = settings.connectionName;
                username = settings.username;
                password = settings.savePassword ? settings.password : "";
                savePassword = settings.savePassword;
                databaseVersion = settings.databaseVersion == null ? "Не указана" : settings.databaseVersion;
                host = settings.host;
                port = settings.port;
                sid = settings.sid;
                globalName = settings.globalName;
                alias = settings.alias;
                driverPath = settings.driverPath;
                jdbcUrl = settings.jdbcUrl;
                withoutUser = settings.withoutUser;
            }
        }
    }

    private static final class AstPrinter extends TreeScanner<Void, Integer> {
        private final CompilationUnitTree unit;
        private final SourcePositions positions;

        private AstPrinter(CompilationUnitTree unit, SourcePositions positions) {
            this.unit = unit;
            this.positions = positions;
        }

        @Override
        public Void scan(Tree tree, Integer depth) {
            if (tree == null) {
                return null;
            }
            int currentDepth = depth == null ? 0 : depth;
            for (int i = 0; i < currentDepth; i++) {
                System.out.print("  ");
            }
            long start = positions.getStartPosition(unit, tree);
            long line = start < 0 ? -1 : unit.getLineMap().getLineNumber(start);
            System.out.println(tree.getKind() + (line > 0 ? " (строка " + line + ")" : ""));
            return super.scan(tree, currentDepth + 1);
        }
    }
}
